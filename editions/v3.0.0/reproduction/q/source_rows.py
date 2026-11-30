"""Match public source rows, trim weights and exact flexknot phases to the replay."""

from argparse import ArgumentParser
from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path

import numpy as np

from replay import DATA, load, require
from verify_inputs import manifest, verify

A_NAMES = {"pantheonplus":"PP","union3":"U3","desy5":"Y5","no_sn":"noSN"}
B_NAMES = {"bao":"desidr2","bao_pantheonplus":"desidr2_pantheonplus",
           "bao_desy5":"desidr2_des5y"}
LEFT = F(1,3)


def arm_a(root):
    entries = {r["path"]:r for r in manifest("A")["files"]}
    archive = load(DATA/"arm-a-counts.json")["cohorts"]
    for cohort,source in A_NAMES.items():
        totals = {"T0":0,"T30":0}
        for i in range(1,5):
            name = f"{source}/chain.{i}.txt"
            r = entries[name]
            with (root/name).open("rb") as stream:
                header = next(stream).removeprefix(b"#").split()
                require(header == [x.encode() for x in r["header"]], f"{name}: changed header")
                index = header.index(b"weight")
                w = []
                for line in stream:
                    fields = line.split()
                    require(len(fields) == len(header),f"{name}: malformed source row")
                    x = F(fields[index].decode("ascii"))
                    require(x > 0 and x.denominator == 1,f"{name}: invalid multiplicity")
                    w.append(x.numerator)
            require(len(w) == r["rows"] == archive[cohort]["T0"]["rows_by_chain"][i-1],
                    f"{name}: bad physical row count")
            totals["T0"] += sum(w)
            totals["T30"] += sum(w[3*len(w)//10:])
        require(all(m == archive[cohort][t]["total_weight"] for t,m in totals.items()),
                f"{cohort}: changed retained weight")
        print(f"Arm A {cohort}: checked physical counts and both trim weights",flush=True)


def catalogue(prefix,n):
    rows = {}
    for column,suffix in enumerate(("_dead-birth.txt","_phys_live-birth.txt")):
        for j,raw in enumerate(prefix.with_name(prefix.name+suffix).read_bytes().splitlines(keepends=True),1):
            tok = tuple(raw.split())
            if not tok:
                continue
            require(len(tok)==(6 if n==2 else 8),"wrong released row width")
            if tok not in rows:
                rows[tok] = ([0,0],sha256(raw).hexdigest())
            lines,_ = rows[tok]
            require(lines[column] == 0,"duplicated physical row within source file")
            lines[column] = j
    ordered = sorted(rows,key=lambda tok:F(tok[-2].decode("ascii")))
    likelihoods = [F(tok[-2].decode("ascii")) for tok in ordered]
    require(all(x<y for x,y in zip(likelihoods,likelihoods[1:])),"changed likelihood order")
    return ordered,rows


def phase_bits(tok,n):
    sigma0,sigma1 = F(tok[2].decode("ascii"))+1,F(tok[-3].decode("ascii"))+1
    if n==2:
        data = ((F(0),sigma0),(F(1),sigma1))
    else:
        knot,sigma = F(tok[3].decode("ascii")),F(tok[4].decode("ascii"))+1
        require(0<knot<1,"invalid flexknot coordinate")
        data = ((F(0),sigma0),(knot,sigma),(F(1),sigma1))
    pieces,clipped = [],[]
    for (a,u),(b,v) in zip(data,data[1:]):
        if b<=LEFT:
            continue
        l = max(a,LEFT)
        u += (v-u)*(l-a)/(b-a)
        clipped.extend((u,v))
        if min(u,v)>=0:
            continue
        if u>=0 or v>=0:
            root=(u*b-v*l)/(u-v)
            l,b=(root,b) if u>=0 else (l,root)
        if pieces and pieces[-1][1]==l and u<0:
            pieces[-1]=(pieces[-1][0],b)
        else:
            pieces.append((l,b))
    if not pieces:
        return int(min(clipped)>0)<<2
    ratio=F(1)
    for x,y in pieces:
        ratio*=y/x
    duration=(1<<4) if ratio**2>=3 else (1<<3)
    topology=(1<<7) if len(pieces)==2 else (
        (1<<6) if pieces[0][0]==LEFT or pieces[0][1]==1 else (1<<5))
    return 1+(int(max(clipped)>0)<<1)+duration+topology


def native_logweights(prefix):
    import anesthetic
    require(anesthetic.__version__ == "2.10.2","expected pinned anesthetic 2.10.2")
    raw = anesthetic.read_chains(str(prefix))
    return raw.logw(beta=1).to_numpy(dtype="<f8")


def arm_b(root,weights):
    archive = load(DATA/"arm-b-expected.json")["cohorts"]
    for name,rec in sorted(archive.items()):
        dataset,k = name.rsplit("_n",1)
        stem = B_NAMES[dataset]
        prefix = root/"chains"/stem/(stem+"_"+k)
        tokens,rows = catalogue(prefix,int(k))
        require(len(tokens)==rec["rows"],f"{name}: source row count change")
        identity = sha256()
        with np.load(DATA/(name+".npz"),allow_pickle=False) as d:
            dead,live,phase = [d[field] for field in ("dead_line","live_line","membership")]
            for i,tok in enumerate(tokens):
                (dline,lline),digest = rows[tok]
                require(dead[i]==dline and live[i]==lline,f"{name}: source line mismatch")
                require(phase_bits(tok,int(k))==phase[i],f"{name}: exact phase mismatch")
                identity.update(f"{digest} {dline} {lline}\n".encode())
            require(identity.hexdigest()==rec["physical_key_sha256"],f"{name}: source row digest change")
            if weights:
                nominal=native_logweights(prefix)
                require(nominal.tobytes()==d["log_weight"].tobytes(),f"{name}: nominal weight bit mismatch")
        suffix = " and exact nominal log weights" if weights else ""
        print(f"Arm B {name}: checked source identity and exact phase{suffix}",flush=True)


if __name__ == "__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("arm",choices=("A","B"))
    parser.add_argument("root",type=Path)
    parser.add_argument("--native-weights",action="store_true")
    args=parser.parse_args()
    if args.arm=="A" and args.native_weights:
        parser.error("--native-weights is for Arm B")
    verify(args.arm,args.root)
    if args.arm=="A":
        arm_a(args.root)
    else:
        arm_b(args.root,args.native_weights)
