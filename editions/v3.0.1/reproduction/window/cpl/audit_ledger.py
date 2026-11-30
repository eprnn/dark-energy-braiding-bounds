"""Independent Boolean closure and exact accounting of the stored proof ledger."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

import numpy as np

from original import PHANTOM_WEIGHT, RATIOS, load, require

RUN_RATIOS = ("3/50", "2/25", "1/10", "3/25", "7/50", "4/25", "9/50", "1/5", "11/50")
CLASSES = ("U", "C1")


def all_closure(short, direct):
    negative_allowed = direct == 1
    positive_allowed = direct == -1
    negative_allowed[0] |= short == 1
    positive_allowed[0] |= short == -1
    negative_allowed = np.logical_or.accumulate(negative_allowed[:, :, ::-1], axis=2)[:, :, ::-1]
    positive_allowed = np.logical_or.accumulate(positive_allowed, axis=2)
    negative_allowed[:, 1] |= negative_allowed[:, 0]
    positive_allowed[:, 0] |= positive_allowed[:, 1]
    negative_allowed[1] |= negative_allowed[0]
    positive_allowed[0] |= positive_allowed[1]
    conflict = np.any(negative_allowed & positive_allowed, axis=(0,1,2))
    status = negative_allowed.astype(np.int8)-positive_allowed.astype(np.int8)
    # A conflict at any cell quarantines that physical row across the complete grid.
    status[...,conflict] = 0
    return status, conflict


def audited_short(old):
    output = []
    for target in map(Fraction, RUN_RATIOS):
        lo = [i for i, point in enumerate(map(Fraction, RATIOS)) if point <= target]
        hi = [i for i, point in enumerate(map(Fraction, RATIOS)) if point >= target]
        good = np.any(old[lo] == -1,axis=0)
        bad = np.any(old[hi] == 1,axis=0)
        require(not np.any(good & bad), "Incoherent short archive")
        output.append(bad.astype(np.int8)-good.astype(np.int8))
    return np.stack(output,axis=1)


def conservative_bands(result, base, cohort, status, direct, conflict):
    weights = base["weight"]
    W = int(weights[cohort].sum())
    require(W == PHANTOM_WEIGHT and W == result["original_cohort_weight"], "Cohort weight")
    require(result["conflict_rows"] == int(conflict.sum()), "Conflict count")
    require(result["original_cohort_rows"] == int(cohort.sum()),"Cohort row count")
    require(tuple(result["ratios"]) == RUN_RATIOS and tuple(result["classes"]) == CLASSES,"Grid labels")
    require(result["left_endpoints"] == ["1/3","1/5"],"Exact windows")

    def sumw(flags):
        return int(weights[cohort & flags].sum())

    cells = 0
    for c,cls in enumerate(CLASSES):
        for j,ratio in enumerate(RUN_RATIOS):
            record = result["cells"][cls][ratio]
            for d,domain in enumerate(("z2","z4")):
                signs = status[d,c,j]
                actual = (sumw(signs==1),sumw(signs==-1),sumw(signs==0))
                require(actual == tuple(record[domain][key] for key in ("excluded","compatible","unresolved")),
                        "Exact individual weights")
                require(sum(actual)==W,"Exclusive labels cover the frozen denominator")
                direct_count = [sumw((direct[d,c,j] == sign) & ~conflict) for sign in (1,-1)]
                require(direct_count == [record[domain]["direct_exclusion_same_grid"],
                                         record[domain]["direct_positive_same_grid"]], "Direct proof coverage")
                cells += 1
            short,long = status[:,c,j]
            certain = sumw((short==-1)&(long==1))
            possible = sumw((short!=1)&(long!=-1))
            require(record["paired_certain"] == certain <= possible == record["paired_possible"], "Paired weights")
            inherit = sumw(short==1)
            require(inherit==record["z4"]["inherited_exclusion"],"Inherited exclusion")
            require(sumw((long==1)&(short!=1)) == record["z4"]["exclusion_beyond_inheritance"],
                    "New outer exclusion")
    return cells


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("folder",type=Path,nargs="?", default=Path(__file__).resolve().parent/"evidence")
    args = parser.parse_args()
    folder = args.folder
    result = json.loads((folder/"results.json").read_text())
    base,old,cohort=load()
    short = audited_short(old)
    with np.load(folder/"row-status.npz",allow_pickle=False) as stored:
        require(np.array_equal(short,stored["short_archive"]), "Archived lift")
        require(np.array_equal(cohort,stored["cohort"]), "Cohort alignment")
        for key in ("chain","ordinal","weight"):
            require(np.array_equal(base[key],stored[key]), "Row alignment")
        direct = stored["new_direct"]
        require(direct.shape==(2,2,9,len(cohort)) and np.all(np.isin(direct,(-1,0,1)))
                and not np.any(direct[...,~cohort]),"New direct tensor")
        status,conflict=all_closure(short,direct)
        require(np.array_equal(status,stored["status"]),"Closure does not reproduce saved labels")
        require(np.array_equal(conflict,stored["conflict"]),"Conflict quarantine")
        require(np.array_equal(stored["earlier_inherited"][...,~conflict],
                               (status[0]==1)[...,~conflict]),"Inherited row membership")
    cells = conservative_bands(result,base,cohort,status,direct,conflict)
    print(f"Verified all {cells} window-grid distributions and {cells//2} paired weights.")


if __name__=="__main__":
    main()
