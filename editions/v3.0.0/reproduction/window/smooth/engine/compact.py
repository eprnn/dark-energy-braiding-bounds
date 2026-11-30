"""Exact-window conservative Riccati barriers for Astra smooth-bin histories."""

from dataclasses import dataclass
from functools import lru_cache
from hashlib import sha256

from flint import arb, ctx, fmpq as Q

from background import Bounds, ParameterBox, PRECISION, SCALE, Source
from inherited_barrier import (CAP_ONE, UNCAPPED, Field, Exclusion,
                               _propose_segment, knot_start, threshold)
from tanh_table import exact

EDGES = (Q(7,10),Q(7,5),Q(21,10))
AMPLITUDES = {"U":UNCAPPED,"C1":CAP_ONE}


@dataclass(frozen=True)
class Window:
    z_max: int

    def __post_init__(self):
        if type(self.z_max) is not int or self.z_max not in (2,4):
            raise ValueError("expected exact registered endpoint z=2 or z=4")

    @property
    def left(self):
        return Q(1,1+self.z_max)

    def record(self):
        return {"z_max":self.z_max,"a_left":str(self.left),"a_right":"1"}


@lru_cache(maxsize=2)
def nodes(window):
    left = window.left
    grid = {left+(1-left)*i/128 for i in range(129)}
    if window.z_max > 2:
        grid.add(Q(1,3))
    for edge in EDGES:
        if edge >= window.z_max:
            continue
        for j in range(-16,17):
            a = 1/(1+edge+Q(j,400))
            if left<a<1:
                grid.add(a)
    mesh = tuple(sorted(grid))
    if 2*(len(mesh)-1)>512:
        raise ValueError("mesh and its replay exceed the closed-cell cap")
    return mesh


def mesh_hash(mesh):
    return sha256(("\n".join(map(str,mesh))+"\n").encode()).hexdigest()


@lru_cache(maxsize=2)
def source(window):
    return Source("A",z_max=window.z_max)


@lru_cache(maxsize=8192)
def binding(window,hull):
    return source(window).bind(ParameterBox.parse("A",hull))


def packed_hull(box):
    if len(box)!=6 or any(type(lo) is not int or type(hi) is not int or hi<lo for lo,hi in box):
        raise ValueError("invalid packed interval endpoints")
    return tuple((Q(lo,SCALE),Q(hi,SCALE)) for lo,hi in box)


@lru_cache(maxsize=131072)
def field(window,hull,i):
    bounds = binding(window,hull)
    if bounds is None:
        return None
    lo,hi = nodes(window)[i:i+2]
    provider = source(window)
    geom = provider.geometry(lo,hi)
    sigma,log_x = provider.w_log_x(bounds,geom)
    x,de = log_x.exp(),bounds.dark_fraction
    excess = Bounds(0,bounds.residual_hi*(lo**-4-lo**-3)).ball()
    e2 = ((1-de)*geom.dust+de*x+excess).max(geom.dust.min(x))
    if not e2.is_finite() or not e2>0:
        return None
    e,t = e2.sqrt(),3*de*x*sigma
    if not e.is_finite() or not t.is_finite() or not e>0:
        return None
    return Field(1/(2*hi**2),t.upper().fmpq(),e.lower().fmpq(),e.upper().fmpq())


@dataclass(frozen=True)
class Candidate:
    window: Window
    ratio: Q
    amplitude: str
    slopes: tuple[Q,...]

    def __post_init__(self):
        if self.ratio<=0 or self.amplitude not in AMPLITUDES or not self.slopes:
            raise ValueError("invalid comparison candidate")

    def record(self):
        return {"window":self.window.record(),"mesh_sha256":mesh_hash(nodes(self.window)),
                "ratio":str(self.ratio),"amplitude":self.amplitude,"compactification_k":"1",
                "slopes":list(map(str,self.slopes))}

    @classmethod
    def parse(cls,record):
        window=Window(record["window"]["z_max"])
        if record["window"]!=window.record() or record["mesh_sha256"]!=mesh_hash(nodes(window)) or (
            record["compactification_k"]!="1"
        ):
            raise ValueError("candidate window or mesh identity changed")
        return cls(window,exact(record["ratio"]),record["amplitude"],tuple(map(exact,record["slopes"])))


def propose(window,hull,ratio,amplitude):
    ratio=exact(ratio)
    if ratio<=0 or amplitude not in AMPLITUDES:
        raise ValueError("invalid policy")
    mode,k=AMPLITUDES[amplitude],Q(1)
    mesh=nodes(window)
    previous,slopes=None,[]
    with ctx.workprec(PRECISION):
        for i,(lo,hi) in enumerate(zip(mesh[:-1],mesh[1:],strict=True)):
            cell=field(window,hull,i)
            if cell is None:
                return None
            start,_=knot_start(previous,lo,cell.e_hi,k,mode,amplitude=="C1")
            step=_propose_segment(cell,start,hi-lo,ratio,k,hi)
            if step is None:
                return None
            previous,slope=step
            slopes.append(slope)
            if previous>threshold(hi,cell.e_hi,k,mode):
                return Candidate(window,ratio,amplitude,tuple(slopes))
    return None


def verify(window,hull,proof):
    if proof.window!=window:
        raise ValueError("receipt belongs to a different window")
    mesh=nodes(window)
    if not 0<len(proof.slopes)<len(mesh):
        raise ValueError("invalid barrier length")
    mode,k=AMPLITUDES[proof.amplitude],Q(1)
    previous,minimum,resets=None,None,0
    with ctx.workprec(PRECISION):
        for i,slope in enumerate(proof.slopes):
            lo,hi=mesh[i:i+2]
            cell=field(window,hull,i)
            if cell is None:
                return None
            start,reset=knot_start(previous,lo,cell.e_hi,k,mode,proof.amplitude=="C1")
            reset_end=start+(hi-lo)*slope
            if not -1<=reset_end<=1:
                return None
            slack=cell.lower_over(start,reset_end,proof.ratio,k,hi)-slope
            if slack<=0:
                return None
            previous=reset_end
            minimum=slack if minimum is None else min(minimum,slack)
            resets+=int(reset)
        cap=threshold(hi,cell.e_hi,k,mode)
    gap=previous-cap
    return Exclusion(hi,previous,cap,minimum,gap,resets) if gap>0 else None
