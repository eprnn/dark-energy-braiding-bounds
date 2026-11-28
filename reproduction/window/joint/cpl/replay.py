#!/usr/bin/env python3
"""Reaggregate the two frozen flat-CPL earlier-window certificate ledgers."""

import argparse
import hashlib
import json
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

DATA = Path(__file__).resolve().parent / "data"
PINS = {
    "astra.npz": "5d820d81a602090d53a390bb1eb86022795ae9dd3d02301519da29743f0752e6",
    "neon.npz": "60ac0b6ec177629297cc121ac82bc4a0fa114bde44c0598bb832f8bf4472882c",
}
WINDOWS = ("z2", "z4")
CLASSES = ("U", "C1")
RATIOS = tuple(f"0.{i:02d}" for i in range(6, 23, 2))


def require(condition, message):
    if not condition:
        raise ValueError(message)


def load_archive(filename):
    path = DATA / filename
    require(hashlib.sha256(path.read_bytes()).hexdigest() == PINS[filename], f"Invalid pin for {filename}")
    with np.load(path, allow_pickle=False) as archive:
        return dict(archive)


def verify_official(directory, a, n):
    """Independently authenticate and read all four named raw DESI chains."""
    raw_manifest = (DATA / "official-chains.json").read_bytes()
    require(hashlib.sha256(raw_manifest).hexdigest()
            == "e161bbbf3293e05c4fbe26c5510748060703b9e6e266cb3fa286f6f5d3b921a5",
            "Official chain manifest pin mismatch")
    sources = json.loads(raw_manifest)["files"]
    require([source["chain"] for source in sources] == [1,2,3,4], "Expected four official chains")
    keys = ("weight", "w", "wa", "ombh2", "omch2", "H0", "omegal")
    index = 0
    for source in sources:
        chain = source["chain"]
        raw = (directory / f"chain.{chain}.txt").read_bytes()
        require(len(raw) == source["bytes"] and hashlib.sha256(raw).hexdigest() == source["sha256"],
                f"DESI chain {chain} pin mismatch")
        header, ordinal = None, 0
        for line in raw.decode("ascii").splitlines():
            line = line.strip()
            if not line:
                continue
            if line.startswith("#"):
                cols = line.lstrip("#").split()
                if header is None and set(keys) <= set(cols):
                    require(len(cols) == len(set(cols)), "Duplicate raw chain column name")
                    header = cols
                    selected = [cols.index(key) for key in keys]
                continue
            row = line.split()
            require(header is not None and len(row) == len(header), "Misaligned raw chain columns")
            w, w0, wa, ob, oc, h0, ode = (Q(row[i]) for i in selected)
            require(h0 > 0 and ob + oc > 0 and ode > 0 and (ob+oc)/(h0/100)**2 + ode <= 1,
                    "Source density normalization falls outside the physical residual convention")
            ordinal += 1
            require((int(a["chain"][index]),int(a["ordinal"][index]),int(a["weight"][index])) == (chain,ordinal,w),
                    f"Raw row {chain}/{ordinal} identity mismatch")
            x, y, z = 1+w0, 3+3*w0+2*wa, 5+5*w0+4*wa
            ph2, ph4 = min(x,y)<0, min(x,z)<0
            require(ph2 == a["cohort"][index] and ph2 == (x*y<0)
                    and (ph4 and not ph2) == n["new_ph_24"][index] and (min(x,z)>0) == n["pos_z4"][index],
                    f"Raw row {chain}/{ordinal} phase mismatch")
            index += 1
    require(index == len(a["weight"]), "Raw chain census mismatch")


def neon_grid(neon, prefix):
    result = np.array([[-neon[f"{prefix}_{cls}_{r.replace('.', '')}"] for r in RATIOS] for cls in CLASSES])
    require(result.dtype == np.int8 and np.isin(result,(-1,0,1)).all(), f"Invalid Neon {prefix} status")
    return result  # Common encoding is +1 excluded, -1 compatible.


def close(e, c):
    # Exclusion moves to smaller caps, a tighter amplitude class and a longer window.
    # Compatibility moves in the reverse directions.
    e = np.maximum.accumulate(e[:,:,::-1],axis=2)[:,:,::-1].copy()
    c = np.maximum.accumulate(c,axis=2)
    e[:,1] |= e[:,0]
    c[:,0] |= c[:,1]
    e[1] |= e[0]
    c[0] |= c[1]
    return e,c


def status(e,c, context):
    conflict = e & c
    require(not np.any(conflict), f"{context}: {int(conflict.sum())} contradictory row-grid cells")
    return e.astype(np.int8) - c.astype(np.int8)


def mass(w, mask):
    return int(w[mask].sum(dtype=np.int64))


def bracket(lo, hi, W):
    return [str(Q(x, W)) for x in (lo, hi)]


def count(w, labels):
    W = int(w.sum())
    E, C = mass(w,labels == 1), mass(w,labels == -1)
    return dict(E=E,C=C,unresolved=W-E-C,bracket=bracket(E,W-C,W))


def paired(w, short, long):
    lo = mass(w,(short == -1)&(long == 1))
    hi = mass(w,(short != 1)&(long != -1))
    return dict(lower_weight=lo,upper_weight=hi,bracket=bracket(lo,hi,int(w.sum())))


def summarise(w, data):
    W = int(w.sum())
    grid, median = {}, {}
    for i, cls in enumerate(CLASSES):
        grid[cls] = {}
        for j, ratio in enumerate(RATIOS):
            z2,z4 = data[:,i,j]
            grid[cls][ratio] = dict(
                z2=count(w,z2), z4=count(w,z4),
                paired=paired(w,z2,z4),
                z4_exclusion_supported_by_z2=mass(w,(z2==1)&(z4==1)),
            )
        median[cls] = {}
        for window in WINDOWS:
            lower = [r for r,v in grid[cls].items() if 2*v[window]["E"] > W]
            upper = [r for r,v in grid[cls].items() if 2*v[window]["C"] > W]
            median[cls][window] = [max(lower,default=None),min(upper,default=None)]
    return dict(grid=grid,median_critical_cap=median)


def replay(chains):
    a, n = load_archive("astra.npz"), load_archive("neon.npz")
    for ka,kn,offset in (("chain","chain",0),("ordinal","row_idx",1),("weight","w_int",0)):
        require(a[ka].dtype.kind in "iu" and n[kn].dtype.kind in "iu"
                and np.array_equal(a[ka],n[kn]+offset), f"Row identity mismatch in {ka}")
    w, primary, new = a["weight"], a["cohort"], n["new_ph_24"]
    require(w.shape==(61168,) and np.all(w>0) and int(w.sum())==170381, "Bad total multiplicity")
    require(primary.dtype==new.dtype==np.bool_ and np.array_equal(primary,n["ph_z2"])
            and not np.any(primary & new), "Phase mismatch")
    require(int(primary.sum())==61157 and mass(w,primary)==170346 and int(new.sum())==4
            and mass(w,new)==16 and not np.any(a["conflict"]), "Original or new phantom population mismatch")
    require(np.array_equal(np.unique(a["chain"]),[1,2,3,4]), "Bad chain keys")
    for chain in (1,2,3,4):
        order = a["ordinal"][a["chain"]==chain]
        require(np.array_equal(order,np.arange(1,len(order)+1)), f"Invalid chain order at {chain}")
    if chains is not None:
        verify_official(chains,a,n)

    left, direct = a["status"][...,primary], a["new_direct"][...,primary]
    short_archive = a["short_archive"][...,primary]
    seed = np.stack((short_archive,np.zeros_like(short_archive)))
    for grid in (left,direct,seed):
        require(grid.shape==(2,2,9,61157) and grid.dtype==np.int8
                and np.isin(grid,(-1,0,1)).all(), "Invalid Astra status grid")
    proof_e,proof_c = close((seed==1)|(direct==1),(seed==-1)|(direct==-1))
    require(np.array_equal(left,status(proof_e,proof_c,"Astra")), "Astra closure mismatch")

    right = np.stack((neon_grid(n,"z2"), neon_grid(n,"z4")))
    right_long_direct = neon_grid(n,"z4dir")
    require(not np.any(right[...,~primary]) and not np.any(right_long_direct[...,~primary]),
            "Neon signs outside primary cohort")
    right = right[...,primary]
    nd = right_long_direct[...,primary]
    require(np.array_equal(right[1],np.where((nd==0)&(right[0]==1),1,nd)), "Neon transfer mismatch")
    raw_conflicts = int(np.count_nonzero(left * right == -1))
    require(raw_conflicts == 0, f"{raw_conflicts} opposite same-cell signs")
    ne,nc = close(right==1,right==-1)
    right_closed = status(ne,nc,"Neon")
    both = status(*close(proof_e|ne,proof_c|nc),"two-seat union")
    shared = np.where(left==right_closed,left,0)
    w_primary = w[primary]
    return dict(
        selection="DESI DR2 BAO + CMB + DESY5 flat CPL, T0",
        original_window_phantom_rows=int(primary.sum()),original_window_phantom_weight=int(w_primary.sum()),
        newly_phantom_rows=int(new.sum()),newly_phantom_weight=mass(w,new),
        flags_opposite_same_cell=raw_conflicts,flags_opposite_after_closure=0,
        astra=summarise(w_primary,left),neon=summarise(w_primary,right),
        common_closed_signs=summarise(w_primary,shared),joint=summarise(w_primary,both),
    )


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chains",type=Path,help="optional directory of four official hash-pinned chain files")
    ns=parser.parse_args()
    print(json.dumps(replay(ns.chains),indent=2,sort_keys=True))
