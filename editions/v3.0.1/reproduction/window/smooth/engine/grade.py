"""Three-way grades with immutable baseline population and an explicit proof window."""

import numpy as np
from fractions import Fraction

ORIGINAL_GRID = (("U",".04"),("U",".06"),("U",".08"),
                 ("C1",".04"),("C1",".08"),("C1",".10"))
RATES = (".06",".08",".10",".12",".14",".16",".18",".20",".22")
GRID = tuple((amp,r) for amp in ("U","C1") for r in RATES)


def closure(status, grid=GRID):
    if status.ndim!=2 or status.shape[0]!=len(grid) or status.dtype!=np.int8 or (
        not np.all(np.isin(status,(-1,0,1)))
    ):
        raise ValueError("expected signed grade rows on the specified grid")
    ages=[(Fraction(r),amp) for amp,r in grid]
    out=np.zeros_like(status)
    for i,(r,cap) in enumerate(ages):
        excluded=np.any([status[j]==1 for j,(rj,capj) in enumerate(ages) if rj>=r and capj==cap],axis=0)
        compatible=np.any([status[j]==-1 for j,(rj,capj) in enumerate(ages) if rj<=r and capj==cap],axis=0)
        if np.any(excluded&compatible):
            raise ValueError("opposite claims after ratio/class closure")
        out[i]=excluded.astype(np.int8)-compatible.astype(np.int8)
    return out


def join(a,b):
    if a.shape!=b.shape or np.any((a!=0)&(a==-b)):
        raise ValueError("inconsistent direct or transferred grades")
    return closure(np.where(a!=0,a,b))


def paired(baseline,early,*,transfer):
    """Use restriction only after establishing the same residual family."""
    baseline,early=closure(baseline),closure(early)
    if baseline.shape!=early.shape:
        raise ValueError("expected identical frozen row order")
    if not transfer:
        return baseline,early
    from_early=np.where(early==-1,-1,0).astype(np.int8)
    from_baseline=np.where(baseline==1,1,0).astype(np.int8)
    return join(baseline,from_early),join(early,from_baseline)


def bound(counts):
    e,c,u,xe,xc,xu=map(int,counts)
    left,right=e+c+u+xc+xu,e+c+u+xe+xu
    return None if not left or not right else (Fraction(e,left),Fraction(e+u+xe+xu,right))


def summarize(status,ph,weight,chain,ordinal,grid=GRID):
    """Count fixed z<=2 phase weights for both original physical-row trims."""
    n=len(ph)
    if status.shape!=(len(grid),n) or any(x.shape!=(n,) for x in (weight,chain,ordinal)):
        raise ValueError("misaligned frozen population")
    if not np.all(np.isin(ph,(-1,0,1))) or not np.all((weight>0)&(weight<=2**31)):
        raise ValueError("malformed phase or weight input")
    keep=np.empty(n,dtype=bool)
    for c in range(1,5):
        ids=np.flatnonzero(chain==c)
        if not np.array_equal(np.sort(ordinal[ids]),np.arange(len(ids))):
            raise ValueError("nonserial chain ordinals")
        keep[ids]=ordinal[ids]>=3*len(ids)//10
    if not np.all(np.isin(chain,(1,2,3,4))):
        raise ValueError("invalid chain identity")
    answer={}
    for name,rows in (("T0",np.ones(n,bool)),("T30",keep)):
        result={}
        for i,(amp,r) in enumerate(grid):
            a=[int(weight[rows&(ph==p)&(status[i]==s)].sum(dtype=np.int64))
               for p in (1,0) for s in (1,-1,0)]
            result[f"{amp}{r}"]={"counts":a,"interval":None if bound(a) is None else list(map(str,bound(a)))}
        answer[name]={"total_retained":int(weight[rows].sum(dtype=np.int64)),
                      "fixed_phantom_known":int(weight[rows&(ph==1)].sum(dtype=np.int64)),
                      "fixed_phantom_possible":int(weight[rows&(ph!=-1)].sum(dtype=np.int64)),
                      "grid":result}
    return answer

def translate_original(status):
    """Only same-class implications between an original and an extended-grid cap."""
    original=closure(status,ORIGINAL_GRID)
    out=np.zeros((len(GRID),status.shape[1]),dtype=np.int8)
    for i,(amp,r) in enumerate(GRID):
        r=Fraction(r)
        ex=np.any([original[j]==1 for j,(a,t) in enumerate(ORIGINAL_GRID)
                   if a==amp and Fraction(t)>=r],axis=0) if any(
                   a==amp and Fraction(t)>=r for a,t in ORIGINAL_GRID) else False
        yes=np.any([original[j]==-1 for j,(a,t) in enumerate(ORIGINAL_GRID)
                    if a==amp and Fraction(t)<=r],axis=0)
        if np.any(ex&yes):
            raise ValueError("original grades contradict off-grid implication")
        out[i]=np.asarray(ex,dtype=np.int8)-yes.astype(np.int8)
    return out
