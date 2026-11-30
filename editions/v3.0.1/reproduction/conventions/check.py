"""Reconstruct the native scalar sound-speed numerator from a pinned nKGB table."""
import argparse
from decimal import Decimal, localcontext
import hashlib
import json
from pathlib import Path
import re
from statistics import median

import numpy as np


RAYCHAUDHURI_COLUMNS = (
    "z", "H [1/Mpc]", "(.)rho_g", "(.)rho_ur", "(.)rho_b", "(.)rho_cdm",
    "(.)rho_smg", "(.)p_smg", "braiding_smg", "braiding_prime_smg", "cs2num",
)


def check_raychaudhuri(raw, titles):
    """Use separately printed component densities and pressure, without differencing H."""
    positions = [titles.index(name) for name in RAYCHAUDHURI_COLUMNS]
    residuals = []
    with localcontext() as context:
        context.prec = 48
        one = Decimal(1)
        for line in raw.splitlines():
            if not line.strip() or line.startswith(b"#"):
                continue
            tokens = line.split()
            z = Decimal(tokens[positions[0]].decode("ascii"))
            if not 0 <= z <= 2:
                continue
            _, H, photons, radiation, baryons, cdm, scalar, pressure, b, b_tau, native = (
                Decimal(tokens[position].decode("ascii")) for position in positions
            )
            a = one / (one + z)
            rho_total = photons + radiation + baryons + cdm + scalar
            p_total = (photons + radiation) / 3 + pressure
            epsilon = -Decimal(3) * (rho_total + p_total) / (2 * H**2)
            reconstructed = b_tau / (a * H) + (one + epsilon) * b - b*b/2 + 3*(scalar + pressure)/H**2
            error = abs(reconstructed/native - one)
            if not error.is_finite():
                raise ValueError("Nonfinite Raychaudhuri residual")
            residuals.append((error, z))
        if len(residuals) < 3:
            raise ValueError("Insufficient Raychaudhuri sample coverage")
        maximum, worst_z = max(residuals)
        return {"rows": len(residuals), "maximum_relative_q_residual": str(maximum),
                "median_relative_q_residual": str(median(error for error, _ in residuals)),
                "z_at_max": str(worst_z), "decimal_precision": context.prec}


def check(path):
    raw = path.read_bytes()
    titles = None
    for line in raw.splitlines():
        if not line.startswith(b"#"):
            break
        body = line[1:].decode("ascii")
        matches = list(re.finditer(r"(?<!\S)(\d+):\s*", body))
        if matches and [int(m[1]) for m in matches] == list(range(1, len(matches) + 1)):
            titles = [body[m.end():matches[i + 1].start() if i + 1 < len(matches) else None].strip()
                      for i, m in enumerate(matches)]
    if not titles or len(set(titles)) != len(titles):
        raise ValueError("Missing or ambiguous CLASS column header")
    data = np.loadtxt(path)
    if data.ndim != 2 or data.shape[1] != len(titles):
        raise ValueError("Unexpected table shape")

    def col(name):
        return data[:, titles.index(name)]

    a = 1 / (1 + col("z"))
    order = np.argsort(a)
    a = a[order]
    N = np.log(a)
    if not np.all(np.diff(N) > 0):
        raise ValueError("Expected increasing log(a)")
    H, rho, press, b, bp, native = (
        col(name)[order] for name in ("H [1/Mpc]", "(.)rho_smg", "(.)p_smg", "braiding_smg",
                                      "braiding_prime_smg", "cs2num")
    )
    window = (a >= 1/3 - 1e-9) & (a <= 1 + 1e-12)
    for name, expect in [("M*^2_smg", 1), ("M2_running_smg", 0), ("tensor_excess_smg", 0)]:
        if not np.all(col(name)[order][window] == expect):
            raise ValueError("Expected unit and constant Planck mass and luminal tensors")
    if np.count_nonzero(window) < 3 or not np.all(H > 0):
        raise ValueError("Insufficient or nonexpanding table coverage")
    eps = np.gradient(np.log(H), N)
    reconstructed = bp/(a*H) + (1+eps)*b - b*b/2 + 3*(rho+press)/H**2
    relative = np.abs(reconstructed[window]-native[window])/np.maximum(np.abs(native[window]),1e-12)
    z = col("z")[order][window]
    if not np.isfinite(relative).all():
        raise ValueError("Nonfinite residual")
    return {"input_sha256": hashlib.sha256(raw).hexdigest(), "rows": int(window.sum()),
            "z_min": float(z.min()), "z_max": float(z.max()),
            "maximum_floored_relative_q_residual": float(relative.max()),
            "median_floored_relative_q_residual": float(np.median(relative)),
            "z_at_max": float(z[np.argmax(relative)]), "numpy_version": np.__version__,
            "raychaudhuri": check_raychaudhuri(raw, titles)}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("table", type=Path)
    print(json.dumps(check(parser.parse_args().table), indent=2))
