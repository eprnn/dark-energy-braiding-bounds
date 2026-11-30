"""Matched Q-arm background enclosures on an exact scale-factor interval."""

from dataclasses import dataclass
from functools import lru_cache

from flint import arb, ctx, fmpq as Q

from tanh_table import Bounds, TanhTable, exact

LEFT, RIGHT, SCALE, PRECISION = Q(1,3), Q(1), 10**9, 160
EDGES = (Q(7,10),Q(7,5),Q(21,10),Q(10))
SMOOTH = Q(1,50)


@dataclass(frozen=True)
class ParameterBox:
    arm: str
    bounds: tuple[Bounds, ...]
    residual_hi: Q | None = None

    @classmethod
    def parse(cls, arm, bounds):
        values = tuple(Bounds.parse(v) for v in bounds)
        if arm not in ("A","B2","B3") or len(values) != (6 if arm=="A" else 5):
            raise ValueError("unexpected arm coordinates")
        return cls(arm,values)

    def record(self):
        return {"bounds":[v.record() for v in self.bounds],
                "residual_hi":None if self.residual_hi is None else str(self.residual_hi)}


def packed_box(arm, points):
    lo,hi = points.min(axis=0),points.max(axis=0)+1
    if arm=="B2" and (not all(points[:,2]==0) or not all(points[:,1]==points[:,3])):
        raise ValueError("unexpected N2 sentinel")
    b=ParameterBox.parse(arm,[(Q(int(x),SCALE),Q(int(y),SCALE)) for x,y in zip(lo,hi)])
    if arm!="A":
        return b
    upper=Q(SCALE-int((points[:,0]+points[:,1]).min()),SCALE)
    return ParameterBox(arm,b.bounds,upper)


@dataclass(frozen=True)
class _Prepared:
    arm: str
    dust_fraction: arb
    dark_fraction: arb
    residual_hi: Q
    coefficients: tuple[arb,...]
    coefficient_min: Q
    coefficient_max: Q
    knot: Bounds | None


def _prepare(box):
    b = box.bounds
    if box.arm=="A":
        bc,de = b[:2]
        if min(bc.lo,de.lo)<0 or bc.lo+de.lo>1:
            return None
        de = Bounds(de.lo,min(de.hi,1-bc.lo))
        bc = Bounds(bc.lo,min(bc.hi,1-de.lo))
        coefficients = tuple(Bounds(1+w.lo,1+w.hi) for w in b[2:])+(Bounds(0,0),)
        dust_fraction, dark_fraction = bc.ball(),de.ball()
        residual = max(Q(0),1-bc.lo-de.lo)
        if box.residual_hi is not None:
            if box.residual_hi<0:
                return None
            residual=min(residual,box.residual_hi)
        knot = None
    else:
        if not 0<=b[0].lo<=b[0].hi<=1:
            return None
        coefficients = tuple(Bounds(1+w.lo,1+w.hi)
                             for w in ((b[1],b[4]) if box.arm=="B2" else (b[1],b[3],b[4])))
        dust_fraction, dark_fraction = b[0].ball(),Bounds(1-b[0].hi,1-b[0].lo).ball()
        residual = Q(0)
        knot = None if box.arm=="B2" else b[2]
        if knot is not None and not 0<=knot.lo<=knot.hi<=1:
            return None
    return _Prepared(box.arm,dust_fraction,dark_fraction,residual,
                     tuple(v.ball() for v in coefficients),
                     min(v.lo for v in coefficients),max(v.hi for v in coefficients),knot)


@dataclass(frozen=True)
class Geometry:
    a: Bounds
    dust: arb
    log_weight: arb
    sigma_basis: tuple[arb,...] | None = None
    integral_basis: tuple[arb,...] | None = None


def _unit(bounds):
    return bounds.max(arb(0)).min(arb(1))


def _positive(bounds):
    return bounds.max(arb(0))


def _knot_n(a,k):
    if k<=a:
        return arb(0)
    return arb(k/a).log()-1+arb(a/k)


def _knot_0(a,k):
    if k==1 or a==1:
        return arb(0)
    x=max(a,k)
    return (arb(1-x)+k*arb(x).log())/(1-k)


def _value_n(a,k):
    return Q(0) if k<=a else 1-a/k


def _value_0(a,k):
    if a==1:
        return Q(1)
    return Q(0) if k>=a else (a-k)/(1-k)


def _flex_basis(geometry,knot):
    lo,hi = geometry.a.lo,geometry.a.hi
    log_weight = geometry.log_weight
    if knot is None:
        first = Bounds(1-hi,1-lo).ball()
        last = geometry.a.ball()
        i_last = first
        i_first = _positive(log_weight-i_last)
        return (first,last),(i_first,i_last)
    k0,k1=knot.lo,knot.hi
    first=Bounds(_value_n(hi,k0),_value_n(lo,k1)).ball()
    last=Bounds(_value_0(lo,k1),_value_0(hi,k0)).ball()
    mid=_unit(1-first-last)
    i_first=_positive(_knot_n(hi,k0).union(_knot_n(lo,k1)))
    i_last=_positive(_knot_0(hi,k1).union(_knot_0(lo,k0)))
    i_mid=_positive(log_weight-i_first-i_last)
    return (first,mid,last),(i_first,i_mid,i_last)


class Source:
    def __init__(self,arm,*,z_max=2):
        if arm not in ("A","B2","B3"):
            raise ValueError("unknown arm")
        self.arm=arm
        self.z_max=exact(z_max)
        if self.z_max not in (2,4) or (arm != "A" and self.z_max != 2):
            raise ValueError("unsupported proof window")
        self.left=1/(1+self.z_max)
        self.table=TanhTable(EDGES,SMOOTH,tolerance="1e-14",precision=PRECISION,
                             z_max=self.z_max) if arm=="A" else None

    @lru_cache(maxsize=8192)
    def geometry(self,lo,hi):
        a=Bounds(lo,hi)
        if not self.left<=lo<=hi<=RIGHT:
            raise ValueError("scale factor outside Q window")
        with ctx.workprec(PRECISION):
            dust=Bounds(hi**-3,lo**-3).ball()
            log_weight=(-arb(hi).log()).union(-arb(lo).log())
            if self.table is None:
                return Geometry(a,dust,log_weight)
            z0,z1=1/hi-1,1/lo-1
            geometry=self.table.prepare((z0,z1))
            s=geometry.steps
            basis=tuple(_unit(v) for v in (1-s[0],*(x-y for x,y in zip(s[:-1],s[1:])),s[-1]))

            def cumulative(z):
                j=tuple(i.ball() for i in self.table.integrals(z))
                return tuple(_positive(v) for v in
                             (arb(1+z).log()-j[0],*(x-y for x,y in zip(j[:-1],j[1:])),j[-1]))

            low,high=cumulative(z0),cumulative(z1)
            integrated=tuple(_positive(l.lower().union(h.upper())) for l,h in zip(low,high))
            return Geometry(a,dust,log_weight,basis,integrated)

    def bind(self,box):
        if box.arm != self.arm:
            raise ValueError("source and parameter arm mismatch")
        with ctx.workprec(PRECISION):
            return _prepare(box)

    def w_log_x(self,bound,geom):
        sigma_basis,integral_basis=(geom.sigma_basis,geom.integral_basis) if self.arm=="A" else (
            _flex_basis(geom,bound.knot))
        coeff=bound.coefficients
        sigma=sum((c*s for c,s in zip(coeff,sigma_basis)),arb(0))
        log_x=3*sum((c*i for c,i in zip(coeff,integral_basis)),arb(0))
        # Partition of unity and conservation give an independent tighter enclosure.
        values=Bounds(bound.coefficient_min,bound.coefficient_max).ball()
        sigma=sigma.intersection(values)
        log_x=log_x.intersection(3*values*geom.log_weight)
        if self.arm!="A" and geom.a.lo<geom.a.hi:
            origin=self.geometry(geom.a.lo,geom.a.lo)
            _,i0=_flex_basis(origin,bound.knot)
            at_left=3*sum((c*i for c,i in zip(coeff,i0)),arb(0))
            width=arb(geom.a.hi/geom.a.lo).log()
            log_x=log_x.intersection(at_left-3*sigma*arb(0).union(width))
        return sigma,log_x

    def fields(self,bound,geom):
        """Return outward balls for epsilon=aE'/E and the matched D."""
        sigma,log_x=self.w_log_x(bound,geom)
        x=log_x.exp()
        dust=geom.dust
        de=bound.dark_fraction
        dark=de*x
        lo=geom.a.lo
        if self.arm=="A":
            # Residual r=U*a^-3+u, with 0 <= u <= U*(a^-4-a^-3).
            excess=Bounds(0,bound.residual_hi*(lo**-4-lo**-3)).ball()
            e2=(dust+de*(x-dust)+excess).max(dust.min(x))
            pressure=Bounds(0,bound.residual_hi*lo**-4/3).ball()
        else:
            e2=(bound.dust_fraction*dust+dark).max(dust.min(x))
            pressure=arb(0)
        if not e2.is_finite() or not e2>0:
            return None
        eps=-Q(3,2)*(1+(pressure+dark*(sigma-1))/e2)
        d=3*dark*sigma/e2
        if not eps.is_finite() or not d.is_finite():
            return None
        return eps,d
