"""Check the archived synthetic B1 values with the interval solver."""

from flint import arb, ctx, fmpq

from methods import sweep_interval as solver
from verify import require


def main():
    w0, wa = arb("-0.75"), arb("-0.86")
    matter, de, surplus = arb("0.32"), arb("0.68"), arb(0)
    args = (matter, de, surplus, w0 + wa / 4, wa)
    r = solver.R_ARB
    results = {
        "U at .05 excluded": solver.certify_excl_arb(*args, r["0.05"], "U", M=128),
        "U at .06 excluded": solver.certify_excl_arb(*args, r["0.06"], "U", M=256),
        "U at .08 compatible": solver.certify_compat_arb(*args, r["0.08"], 0.08, "U", M=128, n_starts=3),
        "U at .10 compatible": solver.certify_compat_arb(*args, r["0.10"], 0.10, "U", M=128, n_starts=3),
        "C1 at .10 excluded": solver.certify_excl_arb(*args, r["0.10"], "C1", M=256),
        "fixed E, .30 matched clustering density, C1 at .02 compatible": solver.certify_compat_arb(
            arb("0.30"), *args[1:], r["0.02"], 0.02, "C1", M=64, fixed_Om_m_E=matter),
    }
    for description, (verified, cells) in results.items():
        require(verified and cells <= solver.MAX_CELLS, description)
        print(f"{description}, {cells} closed cells.")
    samples = [0.0, -0.75, -0.86, 0.32, 1e-5, 0.3333333333333333]
    require(all(arb(x).is_exact() and arb(x).fmpq() == fmpq(*x.as_integer_ratio()) for x in samples),
            "Arb binary64 conversion must preserve exact dyadic values")
    endpoint = (-arb.pi() / 2).lower()
    require(arb(str(endpoint)).contains(endpoint), "Outward lower-endpoint serialization")
    lo, hi = solver.verified_dyadic_hull(solver.N0_ARB)
    require(arb(lo).union(arb(hi)).contains(solver.N0_ARB), "Initial time hull")
    print(f"B1 controls passed at {ctx.prec} working bits.")


if __name__ == "__main__":
    main()
