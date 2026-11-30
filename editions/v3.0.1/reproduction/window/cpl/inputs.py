"""Locate, verify or download exactly the four official DES Y5 chain files."""

from argparse import ArgumentParser
from pathlib import Path
from urllib.request import urlopen

from original import chain_path, input_specs, require_chain


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory",type=Path)
    parser.add_argument("--download",action="store_true")
    args = parser.parse_args()
    for entry in input_specs():
        path = chain_path(args.directory,entry)
        if not path.exists() and args.download:
            with urlopen(entry["download"],timeout=90) as response:
                raw = response.read(entry["bytes"]+1)
            require_chain(raw,entry)
            path.parent.mkdir(parents=True,exist_ok=True)
            with path.open("xb") as file:
                file.write(raw)
        require_chain(path.read_bytes(),entry)
        print(f"{path.name} length and SHA-256 verified.")


if __name__ == "__main__":
    main()
