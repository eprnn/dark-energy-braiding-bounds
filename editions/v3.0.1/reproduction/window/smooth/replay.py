"""Replay the smooth-bin earlier-window proofs against the official DESY5 chains."""

from argparse import ArgumentParser
from fractions import Fraction
import gzip
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys
from urllib.parse import urlparse
from urllib.request import urlopen

from flint import ctx
import numpy as np

ROOT = Path(__file__).resolve().parent
DATA = ROOT / "data"
ENGINE = ROOT / "engine"
sys.path.insert(0, str(ENGINE))

from grade import GRID, ORIGINAL_GRID, summarize
from phase_v1 import diagnostics
from replay_helpers import Ledger, WINDOWS, need, packed_box, phase_extension, replay_proof, report

COMPANION_SHA256 = {
    "verify_inputs.py": "fa3b1e559c59a622d9fb7a2608ce018c005974b1b78356d087e5bb335097bf02",
    "inputs/DESI-BINNED-MANIFEST.json": "c20e76bb12928cdc65b1f4ca35d315fd51d62c2d154c1bd0ef03ed0419ee8eb0",
    "data/arm-a-counts.json": "44ead24980c356e04d7bc635bd4dbe618b95c1a14001023a0891d51924dc0545",
}
ACCOUNT_SHA256 = "185781c704190402bb168330407268c27f3ae4e85c1a2d9d6522df7350e75164"
PROTOCOL_SHA256 = "8d945c27803b7661bdf1061778dbb88ab97a2d68a73284fc9c696e2120fd8221"
BASELINE_SHA256 = "0360ce13d0325b424958c4c6063502dd5a1381f50cb71c5ee316f12753cd00ce"
UNCHANGED_ENGINE = ("arctan.py", "background.py", "compact.py", "grade.py",
                    "inherited_barrier.py", "tanh_table.py", "synthetic.py")
NUMBER = re.compile(rb"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)(?:[eE][+-]?[0-9]+)?")
SCALE = 10**9
RAW_OTHER = ("ombh2", "omch2", "H0", "omegal")
RAW_W = tuple(f"w_bin_{i}" for i in range(4))
ORIGINAL_PHASE_NAMES = ("ph", "cross", "pos", "topology", "long", "proof_cells")
DIAGNOSTIC_SCALE = (("duration_lo", diagnostics.MASS), ("duration_hi", diagnostics.MASS),
                    ("depth_lo", diagnostics.DEPTH), ("depth_hi", diagnostics.DEPTH))


def require_digest(path, sha):
    with path.open("rb") as stream:
        need(hashlib.file_digest(stream, "sha256").hexdigest() == sha, f"changed SHA-256: {path.name}")
    return path


def read_json(path):
    return json.loads(path.read_bytes())


def read_npz(path):
    with np.load(path, allow_pickle=False) as packet:
        return dict(packet)


def semantic_sha256(arrays):
    """Digest canonical array contents independent of ZIP compression and timestamps."""
    h = hashlib.sha256()
    for name, value in sorted(arrays.items()):
        dtype = value.dtype.newbyteorder("<")
        h.update(json.dumps([name, dtype.str, value.shape], separators=(",", ":")).encode("ascii"))
        h.update(b"\n")
        h.update(value.astype(dtype, copy=False).tobytes(order="C"))
    return h.hexdigest()


def companion(q_root):
    for name, digest in COMPANION_SHA256.items():
        require_digest(q_root / name, digest)
    spec = importlib.util.spec_from_file_location("q_v1_verify_inputs", q_root / "verify_inputs.py")
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    a = helper.manifest("A")
    expected = {f"Y5/chain.{i}.txt" for i in range(1, 5)}
    records = {entry["path"]: entry for entry in a["files"] if entry["path"] in expected}
    need(set(records) == expected, "companion is missing a DESY5 chain")
    return helper, records


def fetch(q_root, input_root):
    helper, records = companion(q_root)
    for name, rec in sorted(records.items()):
        url = urlparse(rec["url"])
        need(url.scheme == "https" and url.hostname == "data.desi.lbl.gov", "unexpected official source host")
        helper.deliver(rec, input_root, lambda: urlopen(rec["url"], timeout=120))
        print(f"Verified {name}", flush=True)


def rational(token):
    need(NUMBER.fullmatch(token) is not None, "malformed source decimal")
    return Fraction(token.decode("ascii"))


def pack_rows(q_root, input_root):
    helper, records = companion(q_root)
    fields = {k: [] for k in ("chain", "ordinal", "weight", "coords", "raw_w", "raw_other")}
    for chain in range(1, 5):
        name = f"Y5/chain.{chain}.txt"
        rec = records[name]
        helper.check_path(input_root, rec)
        total = 0
        with (input_root / name).open("rb") as stream:
            header = next(stream).decode("ascii").removeprefix("#").split()
            need(header == rec["header"], f"{name}: changed source header")
            indices = [header.index(k) for k in ("weight", *RAW_OTHER, *RAW_W)]
            ordinal = -1
            for ordinal, line in enumerate(stream):
                tokens = line.split()
                need(len(tokens) == len(header), f"{name}: changed source row width")
                terms = [tokens[i] for i in indices]
                weight, b, c, h0, de, *w = [rational(t) for t in terms]
                need(weight.denominator == 1 and 0 < weight <= 2**31 and h0 > 0, "invalid weight or H0")
                fields["chain"].append(chain)
                fields["ordinal"].append(ordinal)
                fields["weight"].append(int(weight))
                fields["coords"].append([(v * SCALE).__floor__() for v in ((b+c)/(h0/100)**2, de, *w)])
                fields["raw_other"].append(terms[1:5])
                fields["raw_w"].append(terms[5:])
                total += int(weight)
            need(ordinal + 1 == rec["rows"] and total == rec["total_weight"], f"{name}: changed counts")
    arrays = {k: np.asarray(fields[k], dtype=np.int64) for k in ("chain", "ordinal", "weight", "coords")}
    arrays.update({k: np.asarray(fields[k], dtype="S") for k in ("raw_w", "raw_other")})
    need(arrays["coords"].shape == (142990, 6), "changed source population size")
    return {"scale": np.int64(SCALE), **arrays}


def original_phase(rows):
    geom = diagnostics.Geometry()
    n = len(rows["coords"])
    flat = diagnostics.lambda_flags(rows["coords"], rows["raw_w"])
    out = diagnostics.fallback(n, geom)
    for start in range(0, n, diagnostics.BATCH):
        i = slice(start, min(start + diagnostics.BATCH, n))
        result = diagnostics.phase_diagnostics(rows["coords"][i], geom, flat[i])
        for key, field in result.items():
            out[key][i] = field
    diagnostics.force_flat_lambda(out, flat)
    phase = {k: out[k] for k in ORIGINAL_PHASE_NAMES}
    for key, factor in DIAGNOSTIC_SCALE:
        phase[f"{key}_ticks"] = out[key]
        phase[key] = diagnostics.roundtrip_dyadic(out[key], factor)
    phase.update({k: rows[k] for k in ("chain", "ordinal", "weight")})
    phase["duration_scale"] = np.int64(diagnostics.MASS)
    phase["depth_scale"] = np.int64(diagnostics.DEPTH)
    return phase


def verify_original(q_root, rows, phase, baseline):
    for key in ("chain", "ordinal", "weight"):
        need(np.array_equal(rows[key], phase[key]) and np.array_equal(rows[key], baseline[key]),
             f"baseline physical row alignment changed: {key}")
    for key in ("ph", "cross", "pos", "topology", "long", *(k for k, _ in DIAGNOSTIC_SCALE)):
        need(np.array_equal(phase[key], baseline[key]), f"baseline directed diagnostic differs: {key}")
    ph = np.where(baseline["membership_ph"] == 1, 1, -1).astype(np.int8)
    need(np.all(np.isin(baseline["membership_ph"], (0, 1))) and
         np.array_equal(ph, np.where(phase["ph"] == 1, 1, np.where(phase["ph"] == 0, -1, 0))),
         "baseline phase is unresolved or changed")
    policy = tuple((str(baseline["amplitudes"][a]), str(baseline["ratios"][r]))
                   for a, r in zip(baseline["amplitude_indices"], baseline["ratio_indices"], strict=True))
    need(len(policy) == len(ORIGINAL_GRID) and all(a == aa and Fraction(r) == Fraction(rr)
            for (a, r), (aa, rr) in zip(policy, ORIGINAL_GRID, strict=True)),
         "baseline sign-grid policy changed")
    archival = read_json(require_digest(DATA / "baseline-validation.json", BASELINE_SHA256))
    expected = read_json(q_root / "data/arm-a-counts.json")["cohorts"]["desy5"]
    old = baseline["status"]
    recounted = summarize(old, ph, rows["weight"], rows["chain"], rows["ordinal"], ORIGINAL_GRID)
    need(recounted == archival["count_replay"], "archived baseline recount differs")
    counts = np.bincount(rows["chain"], minlength=5)[1:]
    for trim, summary in recounted.items():
        reference = expected[trim]
        need(summary["total_retained"] == reference["total_weight"], "v1 retained weight differs")
        retained = counts if trim == "T0" else counts - 3 * counts // 10
        need(retained.tolist() == reference["rows_by_chain"], "v1 retained physical chain counts differ")
        for amp, rate in ORIGINAL_GRID:
            result = summary["grid"][amp + rate]
            original = reference["grid"][amp + "_0" + rate]["ph"]
            need(result["counts"] == original["original_counts"] and
                 result["interval"] == original["original_bracket"], "v1 original certification counts differ")
    return ph, old


def replay_receipts(account, rows, ph, old):
    for name, digest in account["sha256"].items():
        require_digest(DATA / name, digest)
    coords = rows["coords"]
    bc, de = coords[:, 0], coords[:, 1]
    physical = (bc > 0) & (de > 0) & (bc + de + 2 <= SCALE)
    ledger = Ledger(old, physical)
    windows = [w.record() for w in WINDOWS]
    tally = 0
    with gzip.open(DATA / "receipts.jsonl.gz", "rt", encoding="utf-8") as stream:
        for line in stream:
            rec = json.loads(line)
            w = windows.index(rec["window"])
            i = GRID.index(tuple(rec["cell"]))
            ids = np.asarray(rec["rows"], dtype=np.int64)
            need(len(ids) > 0 and ids[0] >= 0 and ids[-1] < len(ph) and np.all(np.diff(ids) > 0)
                 and np.all((ph[ids] == 1) & physical[ids]) and np.all(ledger.total[w, i, ids] == 0),
                 "receipt includes ineligible, unsorted or pregraded rows")
            hull = packed_box(coords, ids)
            need(hull == tuple(map(tuple, rec["hull"])), "receipt hull differs from its exact source rows")
            replay_proof(w, i, hull, rec["sign"], rec["details"])
            ledger.add(w, i, ids, rec["sign"], strict=True)
            tally += 1
    need(tally == 7264, "changed number of strict whole-hull receipts")
    grades = read_npz(DATA / "grades.npz")
    replayed = {"phase_z2": ph, "weight": rows["weight"], "chain": rows["chain"],
                "ordinal": rows["ordinal"], "original": ledger.original, "status": ledger.total,
                "direct": ledger.direct}
    need(set(grades) == set(replayed) and all(np.array_equal(grades[k], v) for k, v in replayed.items()),
         "saved grades differ from strict proof replay")
    need(account["account"] == report(ledger, rows, ph), "paired or transferred weights differ")
    need(account["separate_added_phase"] == phase_extension(rows, ph), "separate added-phase report differs")
    return tally


def verify(q_root, input_root, baseline_only):
    ctx.threads = 1
    inputs = read_json(DATA / "source-content.json")
    account = read_json(require_digest(DATA / "account.json", ACCOUNT_SHA256))
    need(not account["conflicts"] and account["protocol_sha256"] == PROTOCOL_SHA256, "wrong protocol or conflict")
    need(account["grid"] == [list(x) for x in GRID] and account["source_pins"] == inputs["original_pins"],
         "archived policy or provenance differs")
    for name in UNCHANGED_ENGINE:
        require_digest(ENGINE / name, account["code_sha256"][name])
    for name, sha in inputs["phase_helpers"].items():
        require_digest(ENGINE / "phase_v1" / name, sha)
    rows = pack_rows(q_root, input_root)
    need(semantic_sha256(rows) == inputs["packed_rows_content_sha256"], "original packed coordinates differ")
    print("PASS four official chain byte hashes and exact archived packed row contents", flush=True)
    phase = original_phase(rows)
    need(semantic_sha256(phase) == inputs["original_phase_content_sha256"], "original phase archive contents differ")
    baseline = read_npz(require_digest(DATA / "baseline-grades.npz", account["source_pins"]["account_arrays"]))
    ph, old = verify_original(q_root, rows, phase, baseline)
    print("PASS outward z<=2 phase results, exact archived grades, and v1 original T0/T30 counts", flush=True)
    if baseline_only:
        return
    tally = replay_receipts(account, rows, ph, old)
    print(f"PASS {tally} strict whole-hull receipts, source-paired grades, transfers and added-phase report",
          flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("fetch", "baseline", "full"))
    parser.add_argument("input_root", type=Path, help="parent directory of Y5/chain.[1-4].txt")
    parser.add_argument("--q-root", required=True, type=Path, help="path to v1.0.1 reproduction/q")
    args = parser.parse_args()
    if args.mode == "fetch":
        fetch(args.q_root, args.input_root)
    else:
        verify(args.q_root, args.input_root, args.mode == "baseline")
