"""Retrieve or verify the official Q source files without redistributing them."""

from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
from tempfile import NamedTemporaryFile
from urllib.parse import urlparse
from urllib.request import urlopen
import zipfile
import zlib

ROOT = Path(__file__).resolve().parent
MANIFESTS = {
    "A": ("DESI-BINNED-MANIFEST.json", "c20e76bb12928cdc65b1f4ca35d315fd51d62c2d154c1bd0ef03ed0419ee8eb0"),
    "B": ("FLEXKNOT-MANIFEST.json", "8b4a83eceb3ca9397cd6e9f6a828349c9cd8f4cdbe7a2e457b9dce5bd588c6d3"),
}


def manifest(arm):
    filename, digest = MANIFESTS[arm]
    raw = (ROOT/"inputs"/filename).read_bytes()
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"{filename}: wrong frozen manifest")
    return json.loads(raw)


def check_stream(stream,rec,dest=None):
    sha = hashlib.sha256()
    count, crc = 0, 0
    while block := stream.read(1024*1024):
        count += len(block)
        if count > rec["bytes"]:
            raise ValueError(f"{rec['path']}: file larger than pinned size")
        sha.update(block)
        crc = zlib.crc32(block,crc)
        if dest is not None:
            dest.write(block)
    if count != rec["bytes"] or sha.hexdigest() != rec["sha256"] or (
        "crc32" in rec and f"{crc:08x}" != rec["crc32"]
    ):
        raise ValueError(f"{rec['path']}: source bytes/checksums differ")


def path_in(root,item):
    rel = Path(item["path"])
    if rel.is_absolute() or ".." in rel.parts:
        raise ValueError(f"nonrelative source path: {rel}")
    return root/rel


def check_path(root,item):
    with path_in(root,item).open("rb") as stream:
        check_stream(stream,item)


def deliver(item,root,source):
    final = path_in(root,item)
    final.parent.mkdir(parents=True,exist_ok=True)
    if final.exists():
        check_path(root,item)
        return
    staged = None
    try:
        with NamedTemporaryFile(dir=final.parent,prefix=".verified-",delete=False) as dest:
            staged = Path(dest.name)
            with source() as stream:
                check_stream(stream,item,dest)
        staged.rename(final)
    finally:
        if staged is not None:
            staged.unlink(missing_ok=True)


def verify(arm,root):
    records = manifest(arm)["files"]
    for item in records:
        check_path(root,item)
    print(f"Arm {arm}: verified {len(records)} official files",flush=True)


def fetch_a(root):
    records = manifest("A")["files"]
    for item in records:
        url = item["url"]
        if urlparse(url).scheme != "https" or urlparse(url).hostname != "data.desi.lbl.gov":
            raise ValueError("unexpected official DESI host")
        deliver(item,root,lambda: urlopen(url,timeout=120))
        print(item["path"],flush=True)
    verify("A",root)


def extract_b(archive,root):
    m = manifest("B")
    if archive.stat().st_size != m["archive_bytes"]:
        raise ValueError("incorrect size of official Zenodo ZIP")
    with archive.open("rb") as stream:
        if hashlib.file_digest(stream,"md5").hexdigest() != m["archive_md5_published"]:
            raise ValueError("incorrect publisher checksum for official Zenodo ZIP")
    with zipfile.ZipFile(archive) as stored:
        names = set(stored.namelist())
        for item in m["files"]:
            # Releases can contain a common outer directory. Require exactly one match.
            rel = item["path"]
            matches = [name for name in names if name == rel or name.endswith("/"+rel)]
            if len(matches) != 1:
                raise ValueError(f"unexpected archive member count for {rel}")
            deliver(item,root,lambda: stored.open(matches[0]))
            print(rel,flush=True)
    verify("B",root)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="mode",required=True)
    local = commands.add_parser("verify")
    local.add_argument("arm",choices=("A","B"))
    local.add_argument("root",type=Path)
    a = commands.add_parser("fetch-a")
    a.add_argument("root",type=Path)
    b = commands.add_parser("extract-b")
    b.add_argument("archive",type=Path)
    b.add_argument("root",type=Path)
    args = parser.parse_args()
    if args.mode == "verify":
        verify(args.arm,args.root)
    elif args.mode == "fetch-a":
        fetch_a(args.root)
    else:
        extract_b(args.archive,args.root)
