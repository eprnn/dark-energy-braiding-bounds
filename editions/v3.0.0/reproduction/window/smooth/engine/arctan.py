"""Common-b C1 witnesses from exact piecewise quadratic arctan profiles."""

from dataclasses import dataclass
from functools import lru_cache
import math

from flint import arb, ctx, fmpq as Q

from background import Bounds, EDGES, PRECISION, RIGHT, SMOOTH, Source

RATIOS = tuple(Q(v) for v in ("1/25","3/50","2/25","1/10"))
CASES = ((2,0),(3,1),(1,0),(2,1),(0,0),(0,1))
LIMIT = 512


def valid_case(index, amplitude):
    if isinstance(index,Q):
        if index<=0 or amplitude not in (0,1):
            raise ValueError("invalid exact policy")
        return index
    if (index,amplitude) not in CASES:
        raise ValueError("case not pinned for Q")
    return RATIOS[index]


@dataclass(frozen=True)
class Candidate:
    initial: Q
    slopes: tuple[Q,...]

    def record(self):
        return {"initial":str(self.initial),"slopes":list(map(str,self.slopes))}

    @classmethod
    def parse(cls, record):
        from tanh_table import exact
        return cls(exact(record["initial"]),tuple(map(exact,record["slopes"])))


@dataclass(frozen=True)
class Certificate:
    cells: int
    slack: Q
    lower_angle_margin: Q
    upper_angle_margin: Q

    def record(self):
        return {
            "cells":self.cells,"theta_derivative_slack":str(self.slack),
            "lower_angle_margin":str(self.lower_angle_margin),
            "upper_angle_margin":str(self.upper_angle_margin),
        }


@dataclass(frozen=True)
class _Cell:
    n0: arb
    length: arb
    geometry: object


@dataclass(frozen=True)
class Bound:
    parameters: object
    fields: tuple[tuple[arb,arb] | None,...]


def _g(eps,d,ratio,t):
    s,c=t.sin(),t.cos()
    return s*s/2+abs(s)*c/ratio-(1+eps)*s*c-d*c*c


def _dg(eps,d,ratio,t):
    s,c=t.sin(),t.cos()
    c2=(2*t).cos()
    sign=arb(1) if t>0 else (arb(-1) if t<0 else Bounds(-1,1).ball())
    return s*c+sign*c2/ratio-(1+eps)*c2+2*d*s*c


def _theta_val(slope,change,t):
    return slope*t+change*t*t/2


def _theta_bounds(slope,change,left,right):
    values=[_theta_val(slope,change,x) for x in (left,right)]
    if change!=0:
        stationary=-slope/change
        if left<stationary<right:
            values.append(_theta_val(slope,change,stationary))
    return Bounds(min(values),max(values))


class Mesh:
    def __init__(self,arm,base_cells=128,*,z_max=2):
        self.source=Source(arm,z_max=z_max)
        self.left=self.source.left
        t=tuple(Q(i,base_cells) for i in range(base_cells+1))
        lattice={self.left+(RIGHT-self.left)*(x+x*x)/2 for x in t}
        if self.source.z_max>2:
            lattice.add(Q(1,3))
        if arm=="A":
            for edge in EDGES:
                for delta in (-6,-3,-1,0,1,3,6):
                    z=edge+SMOOTH*delta
                    if 0<z<self.source.z_max:
                        lattice.add(1/(1+z))
        self.knots=tuple(sorted(lattice))
        if len(self.knots)-1>LIMIT:
            raise ValueError("base mesh exceeds closed-cell cap")
        with ctx.workprec(PRECISION):
            cells=[]
            for lo,hi in zip(self.knots[:-1],self.knots[1:]):
                n0=arb(lo).log()
                length=(arb(hi/lo)).log()
                cells.append(_Cell(n0,length,self.source.geometry(lo,hi)))
            self.cells=tuple(cells)

    def bind(self,box):
        params=self.source.bind(box)
        if params is None:
            return None
        with ctx.workprec(PRECISION):
            return Bound(params,tuple(self.source.fields(params,c.geometry) for c in self.cells))

    @lru_cache(maxsize=8192)
    def sub_geometry(self,cell_index,left,right):
        cell=self.cells[cell_index]
        with ctx.workprec(PRECISION):
            a0=(cell.n0+cell.length*left).exp().lower().fmpq()
            a1=(cell.n0+cell.length*right).exp().upper().fmpq()
        return self.source.geometry(max(self.left,a0),min(RIGHT,a1))

    def verify(self,bound,candidate,index,amplitude):
        ratio=valid_case(index,amplitude)
        if bound is None or len(candidate.slopes)!=len(self.cells)+1:
            return None
        with ctx.workprec(PRECISION):
            return self._verify(bound,candidate,arb(ratio),amplitude)

    def _verify(self,bound,candidate,ratio,amplitude):
        lo=-arb.pi()/ (4 if amplitude else 2)
        hi=arb.pi()/4 if amplitude else arb(2).atan()
        start=arb(candidate.initial)
        count=0
        slack=low_margin=high_margin=None
        zero,one=Q(0),Q(1)
        for i,cell in enumerate(self.cells):
            s0,s1=candidate.slopes[i:i+2]
            change=s1-s0
            stack=[(zero,one)]
            while stack:
                left,right=stack.pop()
                count+=1
                if count>LIMIT:
                    return None
                fields=(bound.fields[i] if left==0 and right==1 else
                        self.source.fields(bound.parameters,self.sub_geometry(i,left,right)))
                if fields is None:
                    return None
                eps,d=fields
                mid=(left+right)/2
                theta_m=start+cell.length*_theta_val(s0,change,mid)
                theta=start+cell.length*_theta_bounds(s0,change,left,right).ball()
                sides=(theta-lo,hi-theta)
                if not all(side>0 for side in sides):
                    # The range uses exact quadratic extrema. An unresolved pole or cap fails closed.
                    return None
                derivative=Bounds(min(s0+change*left,s0+change*right),
                                  max(s0+change*left,s0+change*right)).ball()
                form=arb(s0+change*mid)-_g(eps,d,ratio,theta_m)
                if not form.is_finite() or form.upper()<=0:
                    return None
                variation=(change-_dg(eps,d,ratio,theta)*derivative*cell.length)
                check=form+variation*Bounds(left-mid,right-mid).ball()
                if check>0:
                    ds=check.lower().fmpq()
                    dl,dh=(x.lower().fmpq() for x in sides)
                    slack=ds if slack is None else min(slack,ds)
                    low_margin=dl if low_margin is None else min(low_margin,dl)
                    high_margin=dh if high_margin is None else min(high_margin,dh)
                    continue
                if right-left<=Q(1,512):
                    return None
                stack.append((mid,right))
                stack.append((left,mid))
            start+=cell.length*(s0+s1)/2
        return Certificate(count,slack,low_margin,high_margin)

    def proposals(self,bound,index,amplitude):
        """Heuristic spline proposals. Only verify may certify the result."""
        rate=1/float(valid_case(index,amplitude))
        if bound is None or any(x is None for x in bound.fields):
            return
        limits=tuple((float(e.lower()),float(e.upper()),float(d.lower())) for e,d in bound.fields)
        h=tuple(float(c.length) for c in self.cells)
        lo=-math.pi/(4 if amplitude else 2)
        hi=math.pi/4 if amplitude else math.atan(2)
        settings=((.003,.020),(.0004,.010),(.00008,.005)) if not amplitude else (
            (.002,.025),(.0003,.014),(.00005,.006))

        def upper(i,t):
            s,c=math.sin(t),math.cos(t)
            el,eh,d=limits[i]
            sc=s*c
            return .5*s*s+abs(s)*c*rate-(1+(el if sc>=0 else eh))*sc-d*c*c

        for offset,margin in settings:
            start=theta=lo+offset
            s0=upper(0,start)+margin
            slopes=[s0]
            for i,step in enumerate(h):
                s1=s0
                for j in range(5):
                    end=theta+step*(s0+s1)/2
                    if not lo<end<hi:
                        break
                    s1=max(upper(i,end),upper(min(i+1,len(h)-1),end))+margin
                else:
                    end=theta+step*(s0+s1)/2
                    if lo<end<hi:
                        theta=end
                        s0=s1
                        slopes.append(s1)
                        continue
                break
            if len(slopes)==len(h)+1 and all(map(math.isfinite,slopes)):
                from tanh_table import exact
                yield Candidate(exact(f"{start:.13e}"),tuple(exact(f"{v:.13e}") for v in slopes))

    def find(self,bound,index,amplitude):
        for candidate in self.proposals(bound,index,amplitude):
            certificate=self.verify(bound,candidate,index,amplitude)
            if certificate is not None:
                return candidate,certificate
        return None,None
