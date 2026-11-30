"""Report exact certified and unresolved weights and paired switch bounds."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    arc = json.loads((args.directory / "results.json").read_text())
    total = arc["original_cohort_weight"]
    print(f"DES Y5 T0 fixed original phantom cohort {arc['original_cohort_rows']} rows, weight {total}.")
    print(f"Conflicts {arc['conflict_rows']}, peak RSS {arc['runtime']['peak_rss_kib']} KiB.")
    print("Class R    z2 excluded/compatible/unresolved    z4 excluded/compatible/unresolved    switch [certain,possible]")
    for cls, group in arc["cells"].items():
        for rate, result in group.items():
            cells = ["/".join(str(result[key][state]) for state in ("excluded","compatible","unresolved"))
                     for key in ("z2","z4")]
            paired = [str(Fraction(result[field],total)) for field in ("paired_certain","paired_possible")]
            print(f"{cls:4} {rate:5}   {cells[0]:35}  {cells[1]:35} {paired}")
            for domain in ("z2","z4"):
                state = result[domain]
                print(f"            {domain} shares " + ", ".join(
                    f"{field}={Fraction(state[field],total)}" for field in ("excluded","compatible","unresolved")))


if __name__ == "__main__":
    main()
