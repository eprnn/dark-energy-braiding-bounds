"""Reproduce the joint DESY5 T0 smooth-bin comparison from frozen row signs."""

import argparse
from fractions import Fraction as Q
from hashlib import file_digest
import json
from pathlib import Path

import numpy as np

FIRST_SHA = "f0c083feee14ea11c7c9d956b167b3e4d1784d484940ccf118f20bbdbc175f84"
SECOND_SHA = "96b89ad7d946e90bb63d325b08abf1f456ae24d1aa934f2f683c26581def30f8"
PROTOCOL_SHA = "8d945c27803b7661bdf1061778dbb88ab97a2d68a73284fc9c696e2120fd8221"
SOURCE_SHA = "c20e76bb12928cdc65b1f4ca35d315fd51d62c2d154c1bd0ef03ed0419ee8eb0"
R = ("0.06", "0.08", "0.10", "0.12", "0.14", "0.16", "0.18", "0.20", "0.22")
POLICIES = [(z, cls, r) for z in (2, 4) for cls in ("U", "C1") for r in R]


def require(ok, what):
    if not ok:
        raise ValueError(what)


def check_file(path, expected, size=None):
    with path.open("rb") as data:
        actual = file_digest(data, "sha256").hexdigest()
    require(actual == expected and (size is None or path.stat().st_size == size),
            f"byte pin failed for {path}")


def packet(path, expected):
    check_file(path, expected)
    with np.load(path, allow_pickle=False) as data:
        return dict(data)


def identity(chain, row, weight):
    require(all(v.ndim == 1 and v.dtype.kind in "iu" and len(v) == len(chain)
                for v in (chain, row, weight)), "bad physical row schema")
    i = np.lexsort((row, chain))
    keys = np.column_stack((chain[i], row[i], weight[i]))
    require(np.all(np.isin(keys[:, 0], (1, 2, 3, 4))) and np.all(keys[:, 2] > 0),
            "invalid chain or weight")
    for c in (1, 2, 3, 4):
        serial = keys[keys[:, 0] == c, 1]
        require(len(serial) > 0 and np.array_equal(serial, np.arange(len(serial))),
                "missing or duplicate physical row")
    return keys, i


def signed(data):
    require(data.dtype == np.int8 and np.all(np.isin(data, (-1, 0, 1))),
            "bad signed evidence")
    return data


def easier(a, b, class_check):
    z, c, r = a
    zz, cc, rr = b
    return z <= zz and Q(r) >= Q(rr) and (c == cc or class_check and c == "U" and cc == "C1")


def closure(grades, class_check):
    output = np.zeros_like(grades)
    for i, target in enumerate(POLICIES):
        excl = np.any([grades[k] == 1 for k, origin in enumerate(POLICIES)
                       if easier(origin, target, class_check)], axis=0)
        comp = np.any([grades[k] == -1 for k, origin in enumerate(POLICIES)
                       if easier(target, origin, class_check)], axis=0)
        require(not np.any(excl & comp), f"opposite proofs after restriction at {target}")
        output[i] = excl.astype(np.int8) - comp.astype(np.int8)
    return output


def verify_official(manifest, root, keys, fourth):
    check_file(manifest, SOURCE_SHA)
    files = {r["path"]: r for r in json.loads(manifest.read_text())["files"]}
    offset = 0
    for c in (1, 2, 3, 4):
        name = f"Y5/chain.{c}.txt"
        info = files[name]
        file = root / name
        check_file(file, info["sha256"], info["bytes"])
        serial = 0
        with file.open("rt", encoding="ascii") as stream:
            header = next(stream).strip().lstrip("#").split()
            require(header == info["header"], "official header changed")
            iw, iv = header.index("weight"), header.index("w_bin_3")
            for line in stream:
                text = line.strip()
                if not text or text.startswith("#"):
                    continue
                tok = text.split()
                require(len(tok) == len(header), "unexpected chain data width")
                w, v = Q(tok[iw]), Q(tok[iv])
                require(tuple(map(int, keys[offset])) == (c, serial, w)
                        and bool(fourth[offset]) == (v < -1) and -3 <= v <= 1,
                        "archived weight or fourth-amplitude flag differs from official source")
                offset += 1
                serial += 1
        require(serial == info["rows"], "official row count changed")
    require(offset == len(keys), "official row coverage differs")
    for name in ("Y5/chain.input.yaml", "Y5/chain.updated.yaml"):
        info = files[name]
        path = root / name
        check_file(path, info["sha256"], info["bytes"])
        # The two frozen YAML files use the same simple bounded uniform prior syntax.
        lines = path.read_text().splitlines()
        pos = lines.index("  w_bin_3:")
        require(lines[pos + 1:pos + 4] == ["    prior:", "      min: -3.0", "      max: 1.0"],
                "unexpected fourth-amplitude prior")


def compare(first, second, source_manifest=None, official_root=None):
    a = packet(first, FIRST_SHA)
    b = packet(second, SECOND_SHA)
    ka, ia = identity(a["chain"], a["ordinal"], a["weight"])
    kb, ib = identity(b["chain"], b["row_idx"], b["w_int"])
    require(np.array_equal(ka, kb) and len(ka) == 142990, "different physical rows or weights")
    fourth = b["w3_lt_m1"][ib]
    require(fourth.dtype == np.bool_, "bad fourth-amplitude indicator")
    if source_manifest is not None:
        verify_official(source_manifest, official_root, ka, fourth)
    phase = signed(a["phase_z2"])[ia]
    require(np.array_equal(phase, signed(b["ph_z2"])[ib]) and np.all(phase != 0),
            "original phase mismatch or ambiguity")
    ph = phase == 1
    added = b["new_ph_24"][ib]
    phase4 = signed(b["ph_z4"])[ib]
    require(np.all(phase4[ph] == 1) and np.array_equal(added, ~ph & (phase4 == 1)),
            "extended-phase mask conflicts with the frozen original mask")
    aa = signed(a["status"]).reshape(len(POLICIES), -1)[:, ia][:, ph]
    bb = np.stack([-signed(b[f"z{z}_{c}_{r.replace('.', '')}"])[ib][ph]
                   for z, c, r in POLICIES])
    require(not np.any((aa != 0) & (aa == -bb)), "opposite direct or inherited seat signs")
    raw = np.where(aa != 0, aa, bb).astype(np.int8)
    for grades in (aa, bb, raw):
        closure(grades, class_check=True)
    joined = closure(raw, class_check=False)
    weight = ka[:, 2]
    w = weight[ph]
    D = int(w.sum())

    def mass(flag):
        return int(w[flag].sum())

    i2 = POLICIES.index((2, "U", "0.10"))
    i4 = POLICIES.index((4, "U", "0.10"))
    pair = [mass((joined[i2] == -1) & (joined[i4] == 1)),
            mass((joined[i2] != 1) & (joined[i4] != -1))]
    marg = [max(mass(aa[i4] == 1), mass(bb[i4] == 1)),
            D - max(mass(aa[i4] == -1), mass(bb[i4] == -1))]
    medians = {}
    for z in (2, 4):
        for cls in ("U", "C1"):
            cell = [(r, joined[POLICIES.index((z, cls, r))]) for r in R]
            lo = [(r, mass(s == 1)) for r, s in cell if 2 * mass(s == 1) > D]
            hi = [(r, mass(s == -1)) for r, s in cell if 2 * mass(s == -1) > D]
            medians[f"z{z}/{cls}"] = {"lower": list(lo[-1]) if lo else None,
                                     "upper": list(hi[0]) if hi else None}
    a_weight, p_weight = int(weight[fourth].sum()), int(weight[fourth & ph].sum())
    require((int(weight.sum()), int(ph.sum()), D) == (410205, 142942, 410087)
            and (int(added.sum()), int(weight[added].sum())) == (48, 118),
            "phase census changed")
    require(pair == [356198, 409994] and marg == [350760, 409994],
            "primary joined or unpooled marginal endpoint changed")
    require(medians == {
        "z2/U": {"lower": ["0.06", 361029], "upper": ["0.10", 409599]},
        "z2/C1": {"lower": ["0.10", 365557], "upper": ["0.18", 299923]},
        "z4/U": {"lower": ["0.10", 356684], "upper": ["0.18", 334343]},
        "z4/C1": {"lower": ["0.14", 342651], "upper": None},
    }, "median evidence changed")
    require((a_weight, p_weight) == (345810, 345692), "fourth-amplitude count changed")
    return {
        "protocol_sha256": PROTOCOL_SHA,
        "physical_rows": len(ka), "primary_rows": int(ph.sum()), "primary_weight": D,
        "newly_phantom_rows_outside_primary": int(added.sum()),
        "newly_phantom_weight_outside_primary": int(weight[added].sum()),
        "paired_U_0.10_compatible_z2_excluded_z4": [f"{x}/{D}" for x in pair],
        "unpooled_marginal_intersection_U_0.10_z4": [f"{x}/{D}" for x in marg],
        "median_critical_R_endpoints_and_witness_weights": medians,
        "fourth_amplitude_below_minus_one": {
            "unfiltered_uniform_prior": str(Q(1, 2)),
            "full_posterior": f"{a_weight}/{int(weight.sum())}",
            "posterior_given_original_phantom": f"{p_weight}/{D}",
        },
        "no_opposite_signed_proofs_on_frozen_grid": True,
    }


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("first", type=Path, help="frozen first grades.npz")
    cli.add_argument("second", type=Path, help="frozen second smooth-bin status NPZ")
    cli.add_argument("--source-manifest", type=Path)
    cli.add_argument("--official-root", type=Path)
    args = cli.parse_args()
    if (args.source_manifest is None) != (args.official_root is None):
        cli.error("the optional official-source check needs both arguments")
    print(json.dumps(compare(args.first, args.second, args.source_manifest, args.official_root),
                     indent=2))
