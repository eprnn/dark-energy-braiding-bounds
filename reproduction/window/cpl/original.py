"""Hash-pinned source data and exact DES Y5 T0 row identities."""

from decimal import Decimal
from fractions import Fraction
from hashlib import file_digest, sha256
import json
from pathlib import Path

import numpy as np

HERE = Path(__file__).resolve().parent
PINS = json.loads((HERE / "provenance.json").read_text())
RATIOS = ("1/50", "1/25", "1/20", "3/50", "2/25", "1/10")
N_ROWS, N_PHANTOM, PHANTOM_WEIGHT = 61168, 61157, 170346
SCALE = 10**9
IDENTITY = ("chain", "ordinal", "weight", "ph", "cross", "valid")
SOURCE_COLUMNS = ("weight", "ombh2", "omch2", "H0", "omegal", "w", "wa")


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def digest(path):
    with path.open("rb") as f:
        return file_digest(f, "sha256").hexdigest()


def input_specs():
    path = HERE / "inputs.json"
    require(digest(path) == PINS["download_manifest_sha256"], "Official manifest changed")
    return json.loads(path.read_text())["files"]


def chain_path(directory, spec):
    return directory / f"chain.{spec['chain']}.txt"


def require_chain(raw, spec):
    require(len(raw) == spec["bytes"] and sha256(raw).hexdigest() == spec["sha256"],
            f"Official chain {spec['chain']} length or SHA-256 differs")


def rows(directory, spec):
    raw = chain_path(directory, spec).read_bytes()
    require_chain(raw, spec)
    indices = None
    for line in raw.decode("ascii").splitlines():
        line = line.strip()
        if not line:
            continue
        if line.startswith("#"):
            header = line.lstrip("#").split()
            if indices is None and all(x in header for x in SOURCE_COLUMNS):
                require(len(set(header)) == len(header), "Duplicate input column")
                indices = tuple(header.index(x) for x in SOURCE_COLUMNS)
                width = len(header)
            continue
        tokens = line.split()
        require(indices is not None and len(tokens) == width, "Input header or row width")
        weight, ob, oc, hubble, ode, w0, wa = (Fraction(Decimal(tokens[i])) for i in indices)
        require(weight > 0 and weight.denominator == 1 and hubble > 0, "Weight or H0 invalid")
        yield int(weight), (ob+oc)/(hubble/100)**2, ode, w0, wa
    require(indices is not None, "Input header missing")


def array_digest(field):
    return sha256(np.asarray(field,dtype="<i8").tobytes(order="C")).hexdigest()


def check_projection(base):
    hashes = PINS["regenerated_input_int64le_sha256"]
    for key, value in base.items():
        if key in hashes:
            require(array_digest(value) == hashes[key], f"Frozen projection differs for {key}")


def packed_from_chains(directory):
    chain, ordinal, weight, ph, cross, valid, coordinates = [], [], [], [], [], [], []
    widths = {"z2":{"rows":0,"weight":0},"z4":{"rows":0,"weight":0}}
    new = []
    sizes = []
    for entry in input_specs():
        channel = entry["chain"]
        physical_rows = 0
        for row_id, (multiplicity, obc, ode, w0, wa) in enumerate(rows(directory,entry), start=1):
            physical_rows += 1
            a0 = 1+w0
            a2, a4 = 3*a0+2*wa, 5*a0+4*wa
            ph2, ph4 = min(a0,a2)<0, min(a0,a4)<0
            chain.append(channel)
            ordinal.append(row_id)
            weight.append(multiplicity)
            ph.append(ph2)
            cross.append(a0*a2<0)
            valid.append(ode>0 and 1-obc-ode>=0)
            coordinates.append(tuple(int((x*SCALE)//1) for x in (obc,ode,w0,wa)))
            for tag, present in (("z2",ph2),("z4",ph4)):
                widths[tag]["rows"] += int(present)
                widths[tag]["weight"] += multiplicity if present else 0
            if ph4 and not ph2:
                new.append({"chain":channel,"ordinal":row_id,"weight":multiplicity,
                            "one_plus_w_at_0":str(a0),"z2_endpoint_numerator":str(a2),
                            "z4_endpoint_numerator":str(a4)})
        sizes.append({"chain":channel,"size":entry["bytes"],"sha256":entry["sha256"],"rows":physical_rows})
    keys = (*IDENTITY,"coords")
    base = {k:np.asarray(v,dtype=np.int64) for k,v in zip(keys,(chain,ordinal,weight,ph,cross,valid,coordinates),strict=True)}
    check_projection(base)
    appendix = {"columns":["weight","w","wa"],"chains":sizes,"endpoint_counts":widths,
                "newly_phantom_above_z2":{"rows":len(new),"weight":sum(row["weight"] for row in new)},
                "newly_phantom_members":new}
    frozen = HERE / "evidence/phase-appendix.json"
    require(digest(frozen) == PINS["frozen_phase_appendix_sha256"], "Frozen phase receipt digest differs")
    require(appendix == json.loads(frozen.read_text()), "Exact raw census and outer phase do not replay")
    return base


def load(chains=None):
    path = HERE / "prior/desy5-primary.npz"
    require(digest(path) == PINS["prior_projection"]["sha256"], "Prior ledger projection changed")
    with np.load(path,allow_pickle=False) as file:
        base = {key:file[key] for key in IDENTITY}
        prior = file["status"]
    check_projection(base)
    if chains is not None:
        regenerated = packed_from_chains(chains)
        for field in IDENTITY:
            require(np.array_equal(base[field],regenerated[field]),f"Raw row identity {field}")
        base = regenerated
    cohort = base["ph"].astype(bool)
    require(len(cohort)==N_ROWS and int(cohort.sum())==N_PHANTOM and
            int(base["weight"][cohort].sum())==PHANTOM_WEIGHT and int(base["weight"].sum())==170381,
            "Frozen weighted cohort")
    require(np.array_equal(base["ph"],base["cross"]) and np.all(base["valid"]==1) and
            np.all(base["weight"]>0),"Frozen row eligibility")
    require(prior.shape==(6,2,N_ROWS) and np.all(np.isin(prior,(-1,0,1))),"Prior status schema")
    return base,prior,cohort


def check_v1(root):
    pin = PINS["prior_projection"]
    path = root / pin["v1_relative_path"]
    require(digest(path) == pin["v1_sha256"], "v1 DESY5 ledger digest changed")
    base,prior,_ = load()
    with np.load(path,allow_pickle=False) as archive:
        require(np.array_equal(archive[pin["v1_status_field"]],prior),"v1 primary signs differ")
        for key in IDENTITY:
            require(np.array_equal(archive[key],base[key]), f"v1 row alignment {key}")
