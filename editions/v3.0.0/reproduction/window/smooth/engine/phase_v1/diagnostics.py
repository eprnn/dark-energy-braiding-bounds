"""Outward Arm A smooth-bin diagnostics over the pinned Card Q history."""

from dataclasses import dataclass
from fractions import Fraction

import numpy as np
from flint import arb, ctx, fmpq as Q

EDGES = (Q(7, 10), Q(7, 5), Q(21, 10), Q(10))
WIDTH = Q(1, 50)
PRECISION = 192
COEFF = 10**9
BASIS = 2**24
SLOPE = 2**20
MASS = 2**38
WEIGHT = 2**20
DEPTH = 2**22
LOG_GRID = 2**11
EXP_LOW, EXP_HIGH = -11*LOG_GRID, 4*LOG_GRID
BASE_CELLS, SUBDIVISIONS, MAX_CELLS = 81, 16, 512
BATCH = 2048
TOPOLOGY = np.array(["uncertain", "none", "end-attached", "strictly-interior", "two-disjoint"])


def need(condition, message):
    if not condition:
        raise ValueError(message)


def load_helpers():
    from .phase import PreparedPhase
    from .tanh_table import TanhTable
    return PreparedPhase, TanhTable


def round_rational(value, scale, upper):
    scaled = value*scale
    n, d = int(scaled.numerator), int(scaled.denominator)
    return -(-n//d) if upper else n//d


def rounded(interval, scale):
    lo, hi = interval
    return round_rational(lo, scale, False), round_rational(hi, scale, True)


def ball_bounds(value):
    return value.lower().fmpq(), value.upper().fmpq()


def ceil_div(values, denominator):
    # Inputs are checked to stay away from the signed minimum before use.
    return -np.floor_divide(-values, denominator)


@dataclass(frozen=True)
class Cover:
    phase: np.ndarray
    integral: np.ndarray
    derivative: np.ndarray
    mass: np.ndarray
    left: np.ndarray
    right: np.ndarray


class Geometry:
    def __init__(self, base_cells=BASE_CELLS, subdivisions=SUBDIVISIONS):
        PreparedPhase, TanhTable = load_helpers()
        self.base_cells = base_cells
        self.subdivisions = subdivisions
        self.refine_limit = (MAX_CELLS-base_cells)//subdivisions
        need(1 <= base_cells < MAX_CELLS and 1 <= subdivisions and self.refine_limit >= 0, "invalid cell geometry")
        phase = PreparedPhase(EDGES, WIDTH, initial_cells=1, max_cells=1,
                              precision=PRECISION, step_bits=BASIS.bit_length()-1)
        integration = TanhTable(EDGES, WIDTH, precision=PRECISION, tolerance="1e-17")
        nodes = [Q(2*i, base_cells*subdivisions) for i in range(base_cells*subdivisions+1)]
        self.nodes = nodes
        middle = tuple((first+second)/2 for first, second in zip(EDGES[:-1], EDGES[1:], strict=True))

        def p(z):
            t = [phase._step((z-edge)/WIDTH) for edge in EDGES]
            parts = [(BASIS-t[0][1], BASIS-t[0][0])]
            parts.extend((max(0, l0-h1), min(BASIS, h0-l1))
                         for (l0, h0), (l1, h1) in zip(t[:-1], t[1:], strict=True))
            return parts

        with ctx.workprec(PRECISION):
            self.phase_point = np.asarray([p(z) for z in nodes], dtype=np.int64).transpose(0, 2, 1)
            phase_max = [p(z)[i] for i, z in enumerate(middle, 1)]
            integrated = []
            for z in nodes:
                log = ball_bounds(arb(1+z).log())
                j = [(b.lo, b.hi) for b in integration.integrals(z)]
                diffs = [(max(Q(0), log[0]-j[0][1]), log[1]-j[0][0])]
                diffs.extend((max(Q(0), lo0-hi1), hi0-lo1)
                             for (lo0, hi0), (lo1, hi1) in zip(j[:-1], j[1:], strict=True))
                diffs.append(j[-1])
                integrated.append([rounded(ends, BASIS) for ends in diffs])
            self.integral_point = np.asarray(integrated, dtype=np.int64).transpose(0, 2, 1)
            slope_points = []
            for z in nodes:
                slope_row = []
                for edge in EDGES:
                    v = arb(-2*abs(z-edge)/WIDTH).exp()
                    slope = (2/WIDTH)*v/(1+v)**2
                    slope_row.append(rounded(ball_bounds(slope), SLOPE))
                slope_points.append(slope_row)
            self.slope_point = np.asarray(slope_points, dtype=np.int64).transpose(0, 2, 1)
            self.exp_table = np.asarray([rounded(ball_bounds(arb(Q(i,LOG_GRID)).exp()), WEIGHT)
                                         for i in range(EXP_LOW, EXP_HIGH+1)], dtype=np.int64).T
            self.total_mass = rounded(ball_bounds(arb(3).log()), MASS)
            self.long_test = rounded(ball_bounds(arb(3).log()/2), MASS)

            def cover(ends):
                left, right = ends[:-1], ends[1:]
                phase_lo = np.minimum(self.phase_point[left, 0], self.phase_point[right, 0])
                phase_hi = np.maximum(self.phase_point[left, 1], self.phase_point[right, 1])
                slope_lo = np.minimum(self.slope_point[left, 0], self.slope_point[right, 0])
                slope_hi = np.maximum(self.slope_point[left, 1], self.slope_point[right, 1])
                for i, z in enumerate(middle, 1):
                    use = np.fromiter((nodes[l] <= z <= nodes[r] for l,r in zip(left,right,strict=True)),
                                      dtype=bool, count=len(left))
                    phase_hi[use, i] = np.maximum(phase_hi[use, i], phase_max[i-1][1])
                for i, z in enumerate(EDGES):
                    use = np.fromiter((nodes[l] <= z <= nodes[r] for l,r in zip(left,right,strict=True)),
                                      dtype=bool, count=len(left))
                    slope_hi[use, i] = int((1/(2*WIDTH))*SLOPE)
                return Cover(
                    np.stack((phase_lo, phase_hi), axis=1),
                    np.stack((self.integral_point[left, 0], self.integral_point[right, 1]), axis=1),
                    np.stack((slope_lo, slope_hi), axis=1),
                    np.asarray([rounded(ball_bounds(arb((1+nodes[r])/(1+nodes[l])).log()), MASS)
                                for l,r in zip(left,right,strict=True)], dtype=np.int64).T,
                    left, right)

            self.base = cover(np.arange(0, len(nodes), subdivisions))
            self.fine = cover(np.arange(len(nodes)))
        for name, values, cap in (("phase", self.fine.phase, BASIS), ("integrals", self.fine.integral, 2*BASIS),
                                  ("slopes", self.fine.derivative, 25*SLOPE), ("exp", self.exp_table, 2**27)):
            need(np.all((0 <= values) & (values <= cap)), f"unsafe fixed table range for {name}")
        need(np.all(self.fine.mass >= 0), "redshift cell mass must be nonnegative")


def signed_sum(lo, hi, geometry):
    """Four coefficient intervals times a nonnegative integer basis."""
    if geometry.ndim == 3:
        left, right = geometry[:,0].T, geometry[:,1].T

        def mul(coeff, geom):
            return coeff @ geom
    else:
        left, right = geometry[:,:,0], geometry[:,:,1]

        def mul(coeff, geom):
            return np.einsum("ij,ikj->ik", coeff, geom, optimize=False)
    return (mul(np.maximum(lo, 0), left) + mul(np.minimum(lo, 0), right),
            mul(np.maximum(hi, 0), right) + mul(np.minimum(hi, 0), left))


def depth(de_lo, de_hi, elo, ehi, slo, shi, geom):
    denominator = COEFF * (BASIS//LOG_GRID)
    k_lo = np.floor_divide(3*elo, denominator)
    k_hi = ceil_div(3*ehi, denominator)
    need(int(k_lo.min()) >= EXP_LOW and int(k_hi.max()) <= EXP_HIGH, "exp table range")
    f_lo = np.floor_divide(de_lo[:, None] * geom.exp_table[0, k_lo-EXP_LOW], COEFF)
    f_hi = ceil_div(de_hi[:, None] * geom.exp_table[1, k_hi-EXP_LOW], COEFF)
    p_lo = np.floor_divide(-shi, COEFF*(BASIS//WEIGHT))
    p_hi = ceil_div(-slo, COEFF*(BASIS//WEIGHT))
    factor = WEIGHT**2 // DEPTH
    return np.floor_divide(p_lo*np.where(p_lo < 0, f_hi, f_lo), factor), ceil_div(
        p_hi*np.where(p_hi < 0, f_lo, f_hi), factor)


def cell_stats(sigma, derivative, left, right, mass):
    lo, hi = sigma
    gl, gh = derivative
    ll, lh = left
    rl, rh = right
    monotone = (gl > 0) | (gh < 0)
    lo = np.where(monotone, np.maximum(lo, np.minimum(ll, rl)), lo)
    hi = np.where(monotone, np.minimum(hi, np.maximum(lh, rh)), hi)
    uniform_strict = (hi < 0) | (lo > 0)
    endpoint_known = ((lh < 0)|(ll > 0)) & ((rh < 0)|(rl > 0))
    root = monotone & (((lh < 0) & (rl > 0)) | ((rh < 0) & (ll > 0)))
    topology_uncertain = ~(uniform_strict | (monotone & endpoint_known))
    observed_neg = (hi < 0)|(lh < 0)|(rh < 0)
    observed_pos = (lo > 0)|(ll > 0)|(rl > 0)
    observed_nonpos = (hi <= 0)|(lh <= 0)|(rh <= 0)
    counts = (lo < 0, hi > 0, lo <= 0, observed_neg, observed_pos, observed_nonpos,
              root, topology_uncertain, np.where(hi < 0, mass[0], 0), np.where(lo < 0, mass[1], 0))
    refine = (lo <= 0) & (hi >= 0) & ((lo < 0) | (hi > 0))
    return counts, refine


def force_flat_lambda(output, flat):
    for key in ("ph", "cross", "pos", "long", "duration_lo", "duration_hi", "depth_lo", "depth_hi"):
        output[key][flat] = 0
    output["topology"][flat] = TOPOLOGY[1]


def phase_diagnostics(coords, geom, flat=None):
    """Checked integer replay. Six floor-nanounit columns from the Arm A ledger."""
    n = len(coords)
    need(coords.shape == (n,6) and coords.dtype == np.dtype(np.int64) and n, "malformed Arm A lattice")
    de_lo = coords[:,1]
    de_hi = de_lo+1
    w_lo, w_hi = coords[:,2:], coords[:,2:]+1
    # These checks and the fixed table checks bound every int64 intermediate.
    # The largest dot has five terms of at most 3.01e9 * 2**25. A factor 3
    # is applied after the integral dot. The slope dot is smaller than 4 *
    # 4.01e9 * (25 * 2**20). Depth products stay below 2**59.
    need(np.all((de_lo >= 0) & (de_lo <= COEFF)), "dark-energy coordinate outside supported range")
    need(np.all((w_lo >= -3*COEFF) & (w_lo <= COEFF)), "plateau coordinate outside pinned prior range")
    sig_lo, sig_hi = COEFF+w_lo, COEFF+w_hi
    integral_w_lo = np.pad(w_lo, ((0,0),(0,1)), constant_values=-COEFF)
    integral_w_hi = np.pad(w_hi, ((0,0),(0,1)), constant_values=-COEFF)
    sig4_lo = np.pad(sig_lo, ((0,0),(0,1)))
    sig4_hi = np.pad(sig_hi, ((0,0),(0,1)))
    delta_lo = sig4_lo[:,1:] - sig4_hi[:,:-1]
    delta_hi = sig4_hi[:,1:] - sig4_lo[:,:-1]
    base, fine = geom.base, geom.fine
    base_nodes = np.arange(0,len(geom.nodes),geom.subdivisions)
    point = signed_sum(sig_lo, sig_hi, geom.phase_point[base_nodes])
    points_int = signed_sum(integral_w_lo, integral_w_hi, geom.integral_point[base_nodes])
    dp_lo, _ = depth(de_lo,de_hi,*points_int,*point,geom)
    depth_lo = dp_lo.max(axis=1)
    cell_sig = signed_sum(sig_lo,sig_hi,base.phase)
    cell_int = signed_sum(integral_w_lo,integral_w_hi,base.integral)
    _, cell_depth_hi = depth(de_lo,de_hi,*cell_int,*cell_sig,geom)
    coarse, refine = cell_stats(cell_sig, signed_sum(delta_lo,delta_hi,base.derivative),
                                tuple(v[:,:-1] for v in point), tuple(v[:,1:] for v in point), base.mass)
    if flat is not None:
        refine[flat,:] = False
    refine &= np.cumsum(refine,axis=1) <= geom.refine_limit
    rows, cells = np.nonzero(refine)
    totals = [np.sum(v,axis=1,dtype=np.int64) for v in coarse]
    if len(rows):
        fine_ids = cells[:,None]*geom.subdivisions + np.arange(geom.subdivisions)
        n_left, n_right = fine.left[fine_ids], fine.right[fine_ids]
        lower_point = signed_sum(sig_lo[rows],sig_hi[rows],geom.phase_point[n_left])
        upper_point = signed_sum(sig_lo[rows],sig_hi[rows],geom.phase_point[n_right])
        fine_sig = signed_sum(sig_lo[rows],sig_hi[rows],fine.phase[fine_ids])
        fine_counts, _ = cell_stats(fine_sig, signed_sum(delta_lo[rows],delta_hi[rows],fine.derivative[fine_ids]),
                                    lower_point, upper_point, fine.mass[:,fine_ids])
        for axis, (child,parent) in enumerate(zip(fine_counts,coarse,strict=True)):
            correction = child.sum(axis=1,dtype=np.int64) - parent[rows,cells].astype(np.int64)
            np.add.at(totals[axis], rows, correction)
        # Reuse the same certified fine cover for tighter signed depth.
        fine_int = signed_sum(integral_w_lo[rows],integral_w_hi[rows],fine.integral[fine_ids])
        _, child_hi = depth(de_lo[rows],de_hi[rows],*fine_int,*fine_sig,geom)
        cell_depth_hi[rows,cells] = np.minimum(cell_depth_hi[rows,cells],child_hi.max(axis=1))
        fine_node_int = signed_sum(integral_w_lo[rows],integral_w_hi[rows],geom.integral_point[n_left])
        new_lo, _ = depth(de_lo[rows],de_hi[rows],*fine_node_int,*lower_point,geom)
        np.maximum.at(depth_lo,rows,new_lo.max(axis=1))
    depth_hi = cell_depth_hi.max(axis=1)
    may_neg,may_pos,may_nonpos,saw_neg,saw_pos,saw_nonpos,roots,topo_unknown,d_lo,d_hi = totals
    d_hi = np.minimum(geom.total_mass[1],d_hi)
    ph = np.where(saw_neg,1,np.where(may_neg,-1,0)).astype(np.int8)
    cross = np.where((saw_neg>0) & (saw_pos>0),1,np.where((may_neg==0)|(may_pos==0),0,-1)).astype(np.int8)
    pos = np.where(may_nonpos==0,1,np.where(saw_nonpos,0,-1)).astype(np.int8)
    start_negative, end_negative = point[1][:,0]<0, point[1][:,-1]<0
    components = (roots + start_negative + end_negative)//2
    tags = np.where(ph==0,1,0)
    certain = (topo_unknown==0) & (ph==1)
    tags[certain & (components==1)] = np.where(start_negative|end_negative,2,3)[certain & (components==1)]
    tags[certain & (components==2)] = 4
    long = np.where(d_lo>=geom.long_test[1],1,np.where(d_hi<geom.long_test[0],0,-1)).astype(np.int8)
    checked_cells = geom.base_cells + geom.subdivisions*refine.sum(axis=1,dtype=np.int64)
    need(np.all(checked_cells<=MAX_CELLS) and np.all(d_lo<=d_hi) and np.all(depth_lo<=depth_hi), "inconsistent diagnostic bounds")
    output = dict(ph=ph,cross=cross,pos=pos,long=long,topology=TOPOLOGY[tags],
                  duration_lo=d_lo,duration_hi=d_hi,depth_lo=depth_lo,depth_hi=depth_hi,proof_cells=checked_cells)
    if flat is not None:
        force_flat_lambda(output,flat)
    return output


def lambda_flags(coords, raw):
    flat = np.zeros(len(coords),dtype=bool)
    candidates = np.flatnonzero(np.all(coords[:,2:] == -COEFF,axis=1))
    for row in candidates:
        flat[row] = all(Fraction(token.decode("ascii")) == -1 for token in raw[row])
    return flat


def fallback(rows, geom):
    # |1+w| <= 2+1e-9, Omega_DE <= 1+1e-9, and a^3 X <= 3^(3+3e-9).
    # Therefore |Omega_DE a^3 X (-1-w)| < 55 throughout among valid rows.
    return dict(**{name: np.full(rows,-1,dtype=np.int8) for name in ("ph","cross","pos","long")},
                topology=np.full(rows,"uncertain",dtype=TOPOLOGY.dtype),
                duration_lo=np.zeros(rows,dtype=np.int64), duration_hi=np.full(rows,geom.total_mass[1]),
                depth_lo=np.full(rows,-55*DEPTH), depth_hi=np.full(rows,55*DEPTH),
                proof_cells=np.zeros(rows,dtype=np.int64))


def summarize_rows(data, out):
    counts = {}
    for key in ("ph", "cross", "pos", "long", "topology"):
        vals, inv = np.unique(out[key],return_inverse=True)
        counts[key] = {str(v): {"rows": int(np.count_nonzero(inv==i)),
                                "weight": int(data["weight"][inv==i].sum(dtype=np.int64))}
                       for i,v in enumerate(vals)}
    return counts


def roundtrip_dyadic(integer, scale):
    need(np.all(np.abs(integer)<2**53), "dyadic serialization exceeds binary64 exact significand")
    value = np.ldexp(integer.astype(np.float64), 1-scale.bit_length())
    need(np.array_equal(np.ldexp(value,scale.bit_length()-1).astype(np.int64),integer), "inexact dyadic serialization")
    return value


