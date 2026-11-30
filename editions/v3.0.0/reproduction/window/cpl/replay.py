"""Replay exactly the frozen whole-cell proof receipts from official chain bytes."""

from argparse import ArgumentParser
import gzip
import json
from pathlib import Path

from flint import fmpq as Q
import numpy as np

import primal as p
import ratio_barrier as n
import wing_fixed as w
from original import HERE, PHANTOM_WEIGHT, PINS, RATIOS, SCALE, check_v1, digest, load, require

PIN = PINS["protocol_sha256"]
GRID = ("3/50","2/25","1/10","3/25","7/50","4/25","9/50","1/5","11/50")
CLASSES = ("U","C1")
LEFTS = (Q(1,3),Q(1,5))


def verified_fields(value):
    from dataclasses import asdict
    return {k:str(v) for k,v in asdict(value).items() if v is not None and k!="status"}


def verify_evidence(folder):
    manifest = folder/"SHA256SUMS"
    require(digest(manifest)==PINS["frozen_output_roster_sha256"],"Frozen evidence roster changed")
    for name, expected in PINS["unchanged_evaluators"].items():
        require(Path(name).name==name and digest(HERE/name)==expected,f"Frozen evaluator hash mismatch {name}")
    for row in manifest.read_text().splitlines():
        expected,name = row.split("  ",1)
        require(Path(name).name==name and digest(folder/name)==expected,f"Evidence hash mismatch {name}")


def short_archive(old):
    """Lift old statuses onto the pinned grid only in sound directions."""
    result = np.zeros((2, len(GRID), old.shape[-1]), dtype=np.int8)
    for j, ratio in enumerate(map(Q, GRID)):
        for i, historical in enumerate(map(Q, RATIOS)):
            for cls in range(2):
                if ratio >= historical:
                    result[cls, j, old[i, cls] == -1] = -1
                if ratio <= historical:
                    mask = old[i, cls] == 1
                    require(not np.any(result[cls, j, mask] == -1), "Conflicting archived ratio closure")
                    result[cls, j, mask] = 1
    return result


def box_from_rows(coords, rows):
    points = coords[rows]
    lo, hi = points.min(axis=0), points.max(axis=0)
    return n.CPLBox(*(n.Bounds(Q(int(a), SCALE), Q(int(b)+1, SCALE)) for a,b in zip(lo,hi,strict=True)))


def policy(r, cls):
    return p.Policy(GRID[r], 1 if cls else None)


def widened_populations(base, cohort):
    print_w0, print_wa = base["coords"][:, 2:].T
    left4_lo = 5*SCALE + 5*print_w0 + 4*print_wa
    # Each integer coordinate covers the full closed original one-tick input hull.
    negative = left4_lo + 9 < 0
    uncertain = (left4_lo < 0) & ~negative
    weight = base["weight"]
    return {
        "newly_phantom_lower_rows": int((negative & ~cohort).sum()),
        "newly_phantom_lower_weight": int(weight[negative & ~cohort].sum()),
        "newly_phantom_unresolved_rows": int((uncertain & ~cohort).sum()),
        "newly_phantom_unresolved_weight": int(weight[uncertain & ~cohort].sum()),
        "originally_nonphantom_rows": int((~cohort).sum()),
        "originally_nonphantom_weight": int(weight[~cohort].sum()),
    }


class Archive:
    def __init__(self, base, old, cohort):
        self.base, self.cohort = base, cohort
        self.short = short_archive(old)
        shape = (2, *self.short.shape)
        self.direct = np.zeros(shape, dtype=np.int8)
        self.status = self.direct.copy()
        self.inherited = np.zeros(self.short.shape, dtype=bool)
        self.conflict = np.zeros(len(cohort), dtype=bool)
        self.status[0] = self.short
        self.status[1][self.short == 1] = 1
        self.inherited[self.short == 1] = True

    def add(self, domain, cls, ratio, rows, sign):
        """Close a verified sign through ratio, amplitude and window inclusion."""
        require(np.all(self.cohort[rows]), "Proof membership outside original cohort")
        require(np.all(self.direct[domain, cls, ratio, rows] == 0), "Duplicate direct membership")
        self.direct[domain, cls, ratio, rows] = sign
        domains = (domain, 1) if domain == 0 and sign == 1 else ((0, domain) if domain == 1 and sign == -1 else (domain,))
        classes = (0, 1) if (cls == 0 and sign == 1) or (cls == 1 and sign == -1) else (cls,)
        ratios = range(ratio+1) if sign == 1 else range(ratio, len(GRID))
        for d in domains:
            for c in classes:
                for r in ratios:
                    conflicts = self.status[d,c,r,rows] == -sign
                    if np.any(conflicts):
                        self.conflict[rows[conflicts]] = True
                    self.status[d,c,r,rows] = sign
                    if domain == 0 and d == 1 and sign == 1:
                        self.inherited[c,r,rows] = True
        self.status[..., self.conflict] = 0

    def summary(self):
        weights = self.base["weight"]
        valid = self.cohort & ~self.conflict
        state = {}
        for cls, cls_name in enumerate(CLASSES):
            state[cls_name] = {}
            for j, ratio in enumerate(GRID):
                short, long = self.status[:,cls,j]
                short_e, short_c = short == 1, short == -1
                long_e, long_c = long == 1, long == -1
                require(np.all(~short_e | long_e) and np.all(~long_c | short_c), "Restriction conflict")
                certain = int(weights[valid & short_c & long_e].sum())
                possible = int(weights[self.cohort & ~short_e & ~long_c].sum())
                one = {"paired_certain": certain, "paired_possible": possible}
                for i, (key, e, c) in enumerate((("z2", short_e, short_c), ("z4", long_e, long_c))):
                    excluded = int(weights[valid & e].sum())
                    compatible = int(weights[valid & c].sum())
                    ds = self.direct[i,cls,j]
                    one[key] = {"excluded": excluded, "compatible": compatible,
                                "unresolved": PHANTOM_WEIGHT-excluded-compatible,
                                "direct_positive_same_grid": int(weights[valid & (ds == -1)].sum()),
                                "direct_exclusion_same_grid": int(weights[valid & (ds == 1)].sum())}
                one["z4"]["inherited_exclusion"] = int(weights[valid & long_e & self.inherited[cls,j]].sum())
                one["z4"]["exclusion_beyond_inheritance"] = int(
                    weights[valid & long_e & ~self.inherited[cls,j]].sum())
                state[cls_name][ratio] = one
        return state


def replay_one(archive, record, preps):
    domain=LEFTS.index(Q(record["left"]))
    left=LEFTS[domain]
    cls,ratio=CLASSES.index(record["class"]),GRID.index(record["ratio"])
    ids=record["rows"]
    require(bool(ids) and ids==sorted(set(ids)) and ids[0]>=0 and ids[-1]<len(archive.cohort),"Malformed row identities")
    rows=np.array(ids,dtype=np.int64)
    box=box_from_rows(archive.base["coords"],rows)
    require(box.record()==record["box"],"Recomputed floor hull differs from certificate")
    method,sign=record["method"],record["sign"]
    if method=="barrier":
        wanted=n.Barrier.parse(record["certificate"])
        require(sign==1 and wanted.left==left and wanted.ratio==Q(GRID[ratio]) and
                wanted.amplitude==(n.CAP_ONE if cls else n.UNCAPPED),"Wrong exclusion problem")
        proof=n.replay(box,wanted)
        require(proof is not None and proof.record()==record["margins"],"Barrier margins changed")
    else:
        require(sign==-1 and method in ("wing","spectral"),"Wrong compatibility problem")
        pos_box=p.CPLBox.parse(box.record())
        if method=="wing":
            key=(left,64,160)
            if key not in preps: preps[key]=p.Prepared(64,left=left)
            got=w.verify(w.bind(preps[key],pos_box),w.Wing.parse(record["certificate"]),policy(ratio,cls))
        else:
            cand=p.Candidate.parse(record["certificate"])
            require(cand.left==left,"Witness window mismatch")
            key=(left,len(cand.slopes),cand.precision)
            if key not in preps: preps[key]=p.Prepared(key[1],key[2],left=left)
            got=p.verify(preps[key].bind(pos_box,cand.reference),cand,policy(ratio,cls))
        require(got.status=="compatible" and verified_fields(got)==record["margins"],"Witness margins changed")
    archive.add(domain,cls,ratio,rows,sign)


def replay(folder,chains):
    verify_evidence(folder)
    base,old,cohort=load(chains)
    archive=Archive(base,old,cohort)
    preps={}
    count_records=0
    seen_c1=False
    with gzip.open(folder/"certificates.jsonl.gz","rt",encoding="utf-8") as receipts:
        for raw in receipts:
            record=json.loads(raw)

            require(not seen_c1 or record["class"]=="C1","A U receipt was issued after the C1 stage")
            seen_c1 |= record["class"]=="C1"
            replay_one(archive,record,preps)
            count_records+=1
    got=json.loads((folder/"results.json").read_text())
    require(archive.summary()==got["cells"] and got["protocol_sha256"]==PIN,"Weighted accounting changed")
    require(got["input_sha256"] == PINS["frozen_exact_coordinate_input_sha256"] and
            got["archive_sha256"] == PINS["frozen_primary_z2_ledger_sha256"],"Frozen input ancestry changed")
    widened = widened_populations(base,cohort)
    require(widened == got["new_phantom_separate"],"Widened floor-hull census changed")
    exact = json.loads((folder/"phase-appendix.json").read_text())["newly_phantom_above_z2"]
    for key in ("rows","weight"):
        lower = widened[f"newly_phantom_lower_{key}"]
        upper = lower+widened[f"newly_phantom_unresolved_{key}"]
        require(lower<=exact[key]<=upper,"Exact raw appendix outside floor-hull bracket")
    with np.load(folder/"row-status.npz",allow_pickle=False) as stored:
        for key,value in (("status",archive.status),("new_direct",archive.direct),("conflict",archive.conflict),
                          ("earlier_inherited",archive.inherited),("short_archive",archive.short),
                          ("cohort",cohort),("chain",base["chain"]),("ordinal",base["ordinal"]),("weight",base["weight"])):
            require(np.array_equal(stored[key],value),f"Stored row field {key} differs")
    print(f"Replayed {count_records} original-cohort directed certificates over both windows.",flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("chains", type=Path, help="directory containing the four official chain.N.txt files")
    parser.add_argument("--v1", type=Path, help="also cross-check the signed prior against a v1 repository checkout")
    args = parser.parse_args()
    if args.v1:
        check_v1(args.v1)
    replay(HERE/"evidence",args.chains)


if __name__ == "__main__":
    main()
