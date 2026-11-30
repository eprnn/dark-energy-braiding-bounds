"""Recompute Q's certified accounting from the distributed derived evidence."""

from fractions import Fraction as F
from hashlib import sha256
import json
from pathlib import Path

from flint import arb, ctx
import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
CELLS = (
    ("U_0.04", F(1,25), 0), ("U_0.06", F(3,50), 0), ("U_0.08", F(2,25), 0),
    ("C1_0.04", F(1,25), 1), ("C1_0.08", F(2,25), 1), ("C1_0.10", F(1,10), 1),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load(path):
    return json.loads(path.read_text())


def pair(seq):
    return None if seq is None else tuple(map(F, seq))


def ballot_bounds(counts):
    require(len(counts) == 6 and all(type(x) is int and x >= 0 for x in counts),
            "counts must be six nonnegative integers")
    e, c, u, xe, xc, xu = counts
    lo_den, hi_den = e+c+u+xc+xu, e+c+u+xe+xu
    return (F(e, lo_den), F(e+u+xe+xu, hi_den)) if lo_den and hi_den else None


def intersect(a, b):
    require((a is None) == (b is None), "different phase denominator conventions")
    if a is None:
        return None
    lo, hi = max(a[0],b[0]), min(a[1],b[1])
    require(lo <= hi, "disjoint certification brackets")
    return lo,hi


def diff(a, b):
    return None if a is None or b is None else (a[0]-b[1],a[1]-b[0])


def arm_a():
    output = {}
    rows_total = 0
    for name, source in load(DATA/"arm-a-counts.json")["cohorts"].items():
        output[name] = {}
        for trim,row in source.items():
            total = row["total_weight"]
            require(type(total) is int and total > 0,"bad retained total weight")
            require(len(row["rows_by_chain"]) == 4,"expected four physical chains")
            sizes = source["T0"]["rows_by_chain"]
            if trim == "T0":
                rows_total += sum(sizes)
            else:
                require(row["rows_by_chain"] == [n-3*n//10 for n in sizes],
                        "T30 differs from floor(30% physical rows) per chain")
            for phase,mass in row["phase_diagnostics"].items():
                require(0 <= mass["known"] <= mass["possible"] <= total,
                        f"invalid {phase} weight")
            fractions = {p:(F(w["known"],total),F(w["possible"],total))
                         for p,w in row["phase_diagnostics"].items()}
            entries = {}
            for label,_,_ in CELLS:
                values = row["grid"][label]
                entries[label] = cells = {}
                for pop,r in values.items():
                    counts = r["original_counts"]
                    require(sum(counts) <= total,"population exceeds total cohort weight")
                    original = ballot_bounds(counts)
                    require(original == pair(r["original_bracket"]),"original count replay differs")
                    independent = r["independent_counts"]
                    later = None
                    if independent is not None:
                        require(sum(independent) <= total,"independent counts exceed cohort")
                        later = intersect(original,ballot_bounds(independent))
                    if pop == "ph":
                        require(later == pair(r["matched_intersection"]),"marginal intersection differs")
                        expected = row["phase_diagnostics"][pop]
                        require(sum(counts[:3]) == expected["known"] and sum(counts) == expected["possible"],
                                "phase denominator mismatch")
                    cells[pop] = {"original":original,"marginal_intersection":later}
                    if pop == "ph":
                        cells[pop]["difference_from_matched_cpl"] = diff(later,pair(r["matched_cpl_bracket"]))
            output[name][trim] = {"total_weight":total,"retained_rows_by_chain":row["rows_by_chain"],
                                  "phase_incidence":fractions,"grid":entries}
    require(rows_total == 523321,"unexpected total Arm A source rows")
    return output


def closure(status):
    closed = np.zeros_like(status)
    for i,(_,r,k) in enumerate(CELLS):
        excluded = np.any([status[j] == 1 for j,(_,rj,kj) in enumerate(CELLS)
                           if rj >= r and kj <= k], axis=0)
        compatible = np.any([status[j] == -1 for j,(_,rj,kj) in enumerate(CELLS)
                             if rj <= r and kj >= k], axis=0)
        require(not np.any(excluded & compatible),"contradiction under class/rate dominance")
        closed[i] = excluded.astype(np.int8)-compatible.astype(np.int8)
    return closed


def exact_ball(x):
    v = F(float(x))
    return arb(v.numerator)/arb(v.denominator)


def outward(x, upper=False):
    span = (x.upper() if upper else x.lower()) * 10**16
    n = span.upper().ceil() if upper else span.lower().floor()
    return F(int(n.unique_fmpz()),10**16)


def mass(weights,mask):
    return sum((weights[i] for i in np.flatnonzero(mask)),arb(0))


def arm_b():
    expected = load(DATA/"arm-b-expected.json")
    distributions = expected["membership_bit_order"]
    output = {}
    for name,r in expected["cohorts"].items():
        src = DATA/(name+".npz")
        require(sha256(src.read_bytes()).hexdigest()==r["sha256"],f"{name}: bad derived input hash")
        with np.load(src,allow_pickle=False) as bundle:
            data = dict(bundle)
        size = r["rows"]
        a,b,j = (data[k] for k in ("original_status","independent_status","joint_status"))
        for status in (a,b,j):
            require(status.shape == (len(CELLS),size) and status.dtype == np.int8
                    and np.all(np.isin(status,(-1,0,1))),f"{name}: malformed sign grid")
            require(np.array_equal(status,closure(status)),f"{name}: sign grid lacks required implications")
        require(not np.any((a != 0) & (a == -b)),f"{name}: opposite certificates")
        u = closure(np.where(a != 0,a,b))
        require(np.array_equal(u,j),f"{name}: archived union differs")
        flags = data["membership"]
        require(flags.shape == (size,) and flags.dtype == np.uint8,"bad phase masks")
        masks = {p:(flags & (1<<bit)) != 0 for bit,p in enumerate(distributions)}
        masks["all"] = np.ones(size,dtype=bool)
        ph = masks["ph"]
        require(not np.any(masks["short"] & masks["long"])
                and np.array_equal(ph,masks["short"] | masks["long"]),"bad duration partition")
        topology = [masks[x].astype(np.uint8) for x in ("strictly-interior","end-attached","two-disjoint")]
        require(np.array_equal(sum(topology),ph.astype(np.uint8)), "bad topology partition")
        require(not np.any(ph & masks["pos"]) and not np.any(masks["cross"] & ~ph),"bad phase subsets")
        dead,live = data["dead_line"],data["live_line"]
        require(dead.shape == live.shape == (size,) and np.array_equal(np.sort(dead),np.arange(1,size+1)),
                "unexpected physical row identifiers")
        require(np.array_equal(np.sort(live[live>0]), np.arange(1,r["deduplicated_live_rows"]+1)),
                "unexpected deduplicated live identifiers")
        log = data["log_weight"]
        require(log.shape == (size,) and log.dtype == np.dtype("<f8") and np.all(np.isfinite(log)),
                "invalid stored nominal log weights")
        grids, counts = {}, {}
        with ctx.workprec(192):
            center = exact_ball(log.max())
            weights = [(exact_ball(x)-center).exp() for x in log]
            totals = {p:mass(weights,mask) for p,mask in masks.items()}
            incidence_ball = totals["ph"]/totals["all"]
            incidence = (outward(incidence_ball),outward(incidence_ball,True))
            require(incidence == pair(r["incidence"]),f"{name}: phase incidence differs")
            for i,(label,_,_) in enumerate(CELLS):
                grid, cell_counts = {}, {}
                for pop,archived in r["grid"][label].items():
                    if pop == "long_minus_short":
                        continue
                    den = totals[pop]
                    mask = masks[pop]
                    cell_counts[pop] = [int(np.count_nonzero(mask & (u[i] == sign)))
                                        for sign in (1,-1,0)]
                    if den == 0:
                        v = None
                    else:
                        e = mass(weights,mask & (u[i] == 1))
                        c = mass(weights,mask & (u[i] == -1))
                        v = max(F(0),outward(e/den)), min(F(1),outward(1-c/den,True))
                    require(v == pair(archived),f"{name}/{label}/{pop}: union bracket differs")
                    grid[pop] = v
                delta = diff(grid["long"],grid["short"])
                require(delta == pair(r["grid"][label]["long_minus_short"]),
                        f"{name}/{label}: duration contrast differs")
                grid["long_minus_short"] = delta
                grids[label] = grid
                counts[label] = cell_counts
        output[name] = {"rows":size,"phase_incidence":incidence,"grid":grids,
                        "joint_counts_excluded_compatible_unresolved":counts}
    require(sum(x["rows"] for x in output.values()) == 166449,"unexpected Arm B row count")
    return output


def headlines(a,b):
    trims = ("T0","T30")
    orig = {t:min(w[t]["grid"]["U_0.04"]["ph"]["original"][0] for w in a.values()) for t in trims}
    new = {t:min(w[t]["grid"]["U_0.04"]["ph"]["marginal_intersection"][0] for w in a.values()) for t in trims}
    phase = {t:min(w[t]["phase_incidence"]["ph"][0] for w in a.values()) for t in trims}
    drop = min(w[t]["grid"]["U_0.04"]["ph"]["marginal_intersection"][0]
               -w[t]["grid"]["U_0.08"]["ph"]["marginal_intersection"][1]
               for w in a.values() for t in trims)
    by_ratio = {g:{n:w["grid"][g]["long_minus_short"] for n,w in b.items()}
                for g in ("U_0.04","U_0.06","C1_0.04")}
    with ctx.workprec(192):
        p3 = 1-arb(15907023)/213847192-(arb(323433)/53461798)*(arb(400)/99).log()
        b_prior = {"n2": F(308599,357604), "n3": (outward(p3),outward(p3,True))}
    return {"arm_a_nominal_amplitude_prior_bracket":(F(".87499"),F(".87502")),
            "arm_b_analytic_prior":b_prior,"arm_a_min_phase_incidence":phase,"arm_a_original_u004_lower_floor":orig,
            "arm_a_matched_u004_lower_floor":new,"arm_a_u004_minus_u008_gap_floor":drop,
            "arm_b_duration_contrasts":by_ratio,
            "arm_b_u006_long_minus_short_gap_floor":min(v[0] for v in by_ratio["U_0.06"].values())}


def json_value(value):
    if isinstance(value,F):
        return str(value)
    raise TypeError(type(value))


if __name__ == "__main__":
    ctx.threads = 1
    a,b = arm_a(),arm_b()
    print(json.dumps({"headlines":headlines(a,b),"arm_a":a,"arm_b":b},
                     default=json_value,indent=2,sort_keys=True))
