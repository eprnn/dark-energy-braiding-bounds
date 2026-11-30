"""Receipt replay and exact paired accounting from the smooth-bin run."""

from fractions import Fraction
from functools import lru_cache

import numpy as np
from flint import ctx, fmpq as Q

import arctan
import compact
from background import ParameterBox
from grade import GRID, closure, join, summarize, translate_original
from tanh_table import exact

WINDOWS = (compact.Window(2), compact.Window(4))
RATS = tuple(exact(rate) for _, rate in GRID)


def need(ok,msg):
    if not ok:
        raise ValueError(msg)


def packed_box(coords,rows):
    data=coords[rows]
    return tuple(zip(map(int,data.min(axis=0)),(int(v)+1 for v in data.max(axis=0)),strict=True))


class Ledger:
    def __init__(self,old,physical):
        n=old.shape[1]
        self.original=np.where(physical[None,:],translate_original(old),0).astype(np.int8)
        self.direct=np.zeros((2,len(GRID),n),dtype=np.int8)
        self.total=np.stack((self.original,np.where(self.original==1,1,0).astype(np.int8)))
        self.conflicts=[]

    def add(self,w,i,ids,sign,*,strict,conflict_context=None):
        # Same-class ratio inference. The two classes are reported separately.
        js=tuple(j for j,(a,r) in enumerate(GRID) if a==GRID[i][0] and
                  (RATS[j]<=RATS[i] if sign==1 else RATS[j]>=RATS[i]))
        ws=(w,1-w) if (w==0 and sign==1) or (w==1 and sign==-1) else (w,)
        bad=np.zeros(len(ids),dtype=bool)
        for ww in ws:
            for j in js:
                bad |= self.total[ww,j,ids]==-sign
        # A sign conflict across nested classes is recorded without promoting either class.
        if (sign==1 and GRID[i][0]=="U") or (sign==-1 and GRID[i][0]=="C1"):
            other=i+9 if i<9 else i-9
            for ww in ws:
                bad |= self.total[ww,other,ids]==-sign
        if np.any(bad):
            if strict:
                raise ValueError("opposite signs in replayed nominal receipt")
            self.conflicts.append({"window":WINDOWS[w].record(),"cell":GRID[i],
                                   "sign":sign,"rows":sorted(map(int,ids[bad])),
                                   "attempted_certificate":conflict_context})
            # Suppress the conflicting evidence pair for publication. This path is audited
            # rather than selectively allowing a subset of a universal receipt to count.
            return False
        self.direct[w,i,ids]=sign
        for ww in ws:
            for j in js:
                self.total[ww,j,ids]=sign
        return True


@lru_cache(maxsize=2)
def pos_mesh(w):
    return arctan.Mesh("A",base_cells=96,z_max=WINDOWS[w].z_max)


@lru_cache(maxsize=2048)
def pos_bind(w,box):
    return pos_mesh(w).bind(ParameterBox.parse("A",compact.packed_hull(box)))


def replay_proof(w,i,box,sign,details):
    if sign==1:
        c=compact.Candidate.parse(details["candidate"])
        need(c.ratio==RATS[i] and c.amplitude==GRID[i][0],"negative policy differs")
        verified=compact.verify(WINDOWS[w],compact.packed_hull(box),c)
    else:
        need(sign==-1,"unknown direct proof sign")
        m=pos_mesh(w)
        need(details["mesh_sha256"]==compact.mesh_hash(m.knots) and
             details["window"]==WINDOWS[w].record(),"witness window or mesh differs")
        c=arctan.Candidate.parse(details["witness"])
        verified=m.verify(pos_bind(w,box),c,RATS[i],int(i>=9))
    need(verified is not None and verified.record()==details["proof"],"certificate replay changed")


def phase_extension(inputs,ph):
    """Classify only old nonphantom rows on the added cells, separately."""
    provider=compact.source(WINDOWS[1])
    mesh=compact.nodes(WINDOWS[1])
    parts=[(lo,hi) for lo,hi in zip(mesh[:-1],mesh[1:],strict=True) if hi<=Q(1,3)]
    coords=inputs["coords"]
    answer={"definite":[],"unresolved":[],"verified_absent":[]}
    with ctx.workprec(compact.PRECISION):
        for i in np.flatnonzero(ph==-1):
            h=compact.packed_hull(packed_box(coords,np.array([i])))
            b=provider.bind(ParameterBox.parse("A",h))
            if b is None:
                answer["unresolved"].append(int(i)); continue
            stack=parts.copy()
            count=0
            unresolved=False
            while stack:
                lo,hi=stack.pop()
                sigma=provider.w_log_x(b,provider.geometry(lo,hi))[0]
                count+=1
                if sigma<0:
                    answer["definite"].append(int(i))
                    break
                if sigma>=0:
                    continue
                m=(lo+hi)/2
                if count+len(stack)+2<=512 and hi-lo>Q(1,10**7):
                    stack.extend(((lo,m),(m,hi)))
                else:
                    unresolved=True
            else:
                answer["unresolved" if unresolved else "verified_absent"].append(int(i))
    return {k:{"rows":ids,"weight":int(inputs["weight"][ids].sum())} for k,ids in answer.items()}


def report(ledger,inputs,ph):
    wt,ch,ord_=[inputs[key] for key in ("weight","chain","ordinal")]
    rec={}
    den=int(wt[ph==1].sum())
    window_local=(join(ledger.original,ledger.direct[0]),closure(ledger.direct[1]))
    for w in (0,1):
        record=summarize(ledger.total[w],ph,wt,ch,ord_)["T0"]
        record["direct_only"]=summarize(ledger.direct[w],ph,wt,ch,ord_)["T0"]["grid"]
        record["restriction_only"]={}
        for i,(amp,r) in enumerate(GRID):
            k=amp+r
            record["grid"][k]["certified_shares_excluded_compatible_unresolved"]=[
                str(Fraction(n,den)) for n in record["grid"][k]["counts"][:3]]
            transfer=(window_local[w][i]==0)&(ph==1)
            record["restriction_only"][k]=[int(wt[transfer&(ledger.total[w,i]==sign)].sum()) for sign in (1,-1)]
        rec[f"z{WINDOWS[w].z_max}"]=record
    rec["paired_compatible_then_excluded"]={}
    rec["original_grid_implications"]=summarize(ledger.original,ph,wt,ch,ord_)["T0"]["grid"]
    for i,(amp,r) in enumerate(GRID):
        left,right=ledger.total[0,i],ledger.total[1,i]
        crossed=(left==-1)&(right==1)&(ph==1)
        undecided=(left!=1)&(right!=-1)&(ph==1)
        k,p=int(wt[crossed].sum()),int(wt[undecided].sum())
        need(k<=p,"paired certificate lower exceeds its admissible upper")
        rec["paired_compatible_then_excluded"][amp+r]={
            "known_weight":k,"possible_weight":p,"original_phantom_weight":den,
            "interval":[str(Fraction(k,den)),str(Fraction(p,den))]}
    return rec
