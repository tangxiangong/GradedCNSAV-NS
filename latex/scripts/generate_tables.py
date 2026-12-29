#!/usr/bin/env python3
"""Validate the time-refinement archive and render its LaTeX tables."""

import argparse
import csv
from fractions import Fraction
from itertools import pairwise, permutations
from math import factorial, isclose, isfinite, log, log2, pi
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT.parent / "GradedCNSAV" / "results"
STUDIES = {"temporal": (8, 0.8), "independent": (16, 0.8), "alternate": (8, 0.76)}
PAIRS = ("TH", "MINI")
TRIALS = tuple(2**j for j in range(3, 9))
REFS = (512, 1024, 2048, 4096)
Row = dict[str, str]


def _load(name: str) -> list[Row]:
    with (DATA / f"{name}.csv").open(encoding="utf-8", newline="") as data:
        rows = list(csv.DictReader(data))
    for row in rows:
        for key, v in row.items():
            if key in ("pair", "below_five_percent"):
                continue
            if not v:
                if key in ("velocity_order", "sav_order") and row["N"] == "8":
                    continue
                if name in {"critical_temporal", "critical_short_layer"}:
                    if (
                        key in ("velocity_change", "nodal_gradient_change", "sav_order")
                        and row["N"] == "64"
                    ):
                        continue
                    if (
                        key in ("velocity_change_order", "nodal_gradient_order")
                        and row["N"] != "256"
                    ):
                        continue
                if (
                    name == "critical_midpoint"
                    and key == "gradient_order"
                    and row["N"] == "64"
                ):
                    continue
                if name == "critical_spatial":
                    if key in ("time_change", "time_change_ratio") and row["N"] == "64":
                        continue
                    if key == "spatial_difference_order" and row["m_coarse"] == "8":
                        continue
            if not v or not isfinite(float(v)):
                raise ValueError(f"Invalid {key} in {row}")
    return rows


def _check(row: Row, key: str, expected: float) -> None:
    if not isclose(float(row[key]), expected, rel_tol=2e-10):
        raise ValueError(f"Expected {key}={expected} in {row}")


def _order(x: str) -> str:
    return f"{float(x):.3f}" if x else "---"


def _sci(x: str) -> str:
    return rf"\num{{{float(x):.3e}}}"


def _table(name: str) -> str:
    rows = _load(name)
    refs = _load(name + "_references")
    m, alpha = STUDIES[name]
    kappa = 1 / (1 - alpha)
    if [(r["pair"], int(r["N"])) for r in rows] != [
        (p, n) for p in PAIRS for n in TRIALS
    ]:
        raise ValueError(f"Missing or reordered trials in {name}")
    if [(r["pair"], int(r["N_coarse"]), int(r["N_fine"])) for r in refs] != [
        (p, a, b) for p in PAIRS for a, b in pairwise(REFS)
    ]:
        raise ValueError(f"Missing or reordered reference runs in {name}")
    for row in rows + refs:
        _check(row, "m", m)
        _check(row, "kappa", kappa)
    lines = []
    for pair in PAIRS:
        trials = [r for r in rows if r["pair"] == pair]
        for i, row in enumerate(trials):
            n, tau = int(row["N"]), float(row["tau"])
            _check(row, "delta", tau**kappa)
            _check(row, "N_ref", REFS[-1])
            a = (1 + (n - 2) / kappa) ** kappa
            b = (1 + (n - 3) / kappa) ** kappa
            if not isclose(2 * tau**kappa + tau * (a - 1) / (a - b), 1, rel_tol=1e-11):
                raise ValueError(f"Grid normalization failed in {row}")
            if n == TRIALS[-1]:
                predicted, _ = _prediction_count(row, 1 / 32)
                if predicted != {0.8: 126, 0.76: 110}[alpha]:
                    raise ValueError(f"Check the reported prediction counts for {row}")
            if i == 0:
                if row["velocity_order"] or row["sav_order"]:
                    raise ValueError("First row cannot have measured orders")
            else:
                prev = trials[i - 1]
                for variable, key in (
                    ("velocity_error", "velocity_order"),
                    ("sav_error", "sav_order"),
                ):
                    _check(
                        row,
                        key,
                        log(float(prev[variable]) / float(row[variable]))
                        / log(float(prev["tau"]) / tau),
                    )
            if float(row["Gplus"]) != 0 or float(row["work"]) != 0:
                raise ValueError(
                    f"Nonzero joint energy growth or work for homogeneous SAV: {row}"
                )
            if max(abs(float(row[k])) for k in ("eta_E", "eta_C")) >= 1.02e-14:
                raise ValueError(
                    f"Energy balance exceeds the reported maximum in {row}"
                )
            if (
                float(row["max_sqrt_t_H1"]) >= 0.711
                or float(row["sum_k_H1_sq"]) >= 1.836
            ):
                raise ValueError(f"Review the printed gradient diagnostics for {row}")
            line = [
                pair,
                str(n),
                _sci(row["tau"]),
                _sci(row["velocity_error"]),
                _order(row["velocity_order"]),
                _sci(row["sav_error"]),
                _order(row["sav_order"]),
            ]
            lines.append(" & ".join(line) + r" \\")
        for i, r in enumerate(rr for rr in refs if rr["pair"] == pair):
            ratio = float(r["velocity_change"]) / float(trials[-1]["velocity_error"])
            _check(r, "ratio_to_finest_error", ratio)
            if r["below_five_percent"] != str(ratio < 0.05).lower():
                raise ValueError(f"Reference flag disagrees with its data in {r}")
            if i > 0 and ratio >= (0.0479 if i == 1 else 0.0121):
                raise ValueError(
                    f"Reference uncertainty exceeds the manuscript value in {r}"
                )
    return "\n".join(lines) + "\n"


def _prediction_count(row: Row, layer: float) -> tuple[int, float]:
    """Reconstruct the last predicted index and its time from the closed mesh formula."""
    intervals = int(row["N"])
    delta, kappa = float(row["delta"]), float(row["kappa"])

    def node(i: int) -> float:
        a = (1 + (i - 2) / kappa) ** kappa
        end = (1 + (intervals - 2) / kappa) ** kappa
        return 2 * delta + (1 - 2 * delta) * (a - 1) / (end - 1)

    cutoff = max([2] + [i for i in range(3, intervals + 1) if node(i) <= layer])
    return cutoff, node(cutoff)


def _critical_time_rows(rows: list[Row]) -> str:
    """Validate consecutive differences and terminal SAV errors for one cutoff."""
    lines = []
    for i in range(len(rows) // 3):
        cases = rows[3 * i : 3 * i + 3]
        for r in cases:
            _check(r, "kappa", 5)
            _check(r, "delta", float(r["tau"]) ** 5)
            if max(abs(float(r[k])) for k in ("eta_E", "eta_C")) > 1e-10:
                raise ValueError(f"Balance failed for {r}")
        for a, b in pairwise(cases):
            denom = log(float(a["tau"]) / float(b["tau"]))
            _check(
                b,
                "sav_order",
                log(float(a["sav_error"]) / float(b["sav_error"])) / denom,
            )
            if a["velocity_change"]:
                for variable, order in (
                    ("velocity_change", "velocity_change_order"),
                    ("nodal_gradient_change", "nodal_gradient_order"),
                ):
                    _check(
                        b, order, log(float(a[variable]) / float(b[variable])) / denom
                    )
        r = cases[-1]
        line = [
            r["pair"],
            r["m"],
            _sci(r["velocity_change"]),
            _order(r["velocity_change_order"]),
            _sci(r["nodal_gradient_change"]),
            _order(r["nodal_gradient_order"]),
            _sci(r["sav_error"]),
            _order(r["sav_order"]),
        ]
        lines.append(" & ".join(line) + r" \\")
    return "\n".join(lines) + "\n"


def _critical_norm_squared() -> Fraction:
    """Integrate the bubble curl using its alternating barycentric expansion."""

    def derivative(direction):
        # Powers 1,2,3 in the determinant already include the bubble factor.
        terms = []
        for power in permutations((1, 2, 3)):
            inversions = sum(a > b for i, a in enumerate(power) for b in power[i + 1 :])
            for variable, factor in ((direction, 1), (0, -1)):
                key = list(power)
                key[variable] -= 1
                terms.append((key, (-1) ** inversions * factor * power[variable]))
        return terms

    def product(u, v):
        value = Fraction(0)
        for p, a in u:
            for q, b in v:
                i, j, k = [x + y for x, y in zip(p, q, strict=True)]
                value += Fraction(
                    a * b * factorial(i) * factorial(j) * factorial(k),
                    factorial(i + j + k + 2),
                )
        return value

    dx, dy = derivative(1), derivative(2)
    for i in range(4):
        for j in range(4 - i):
            for d in (dx, dy):
                if product(d, [((0, i, j), 1)]) != 0:
                    raise ValueError(
                        "An unresolved triangle has a nonzero cubic moment"
                    )

    # Column vectors of the map from the parameter plane to the polygon.
    a, b, c, d = 8, Fraction(6, 5), Fraction(8, 5), 4
    return (
        (d * d + c * c) * product(dx, dx)
        - 2 * (a * c + b * d) * product(dx, dy)
        + (a * a + b * b) * product(dy, dy)
    ) / (a * d - b * c)


def _critical_tables() -> dict[str, str]:
    norm_squared = _critical_norm_squared()
    if norm_squared != Fraction(83, 3908520):
        raise ValueError(
            f"Review the analytical normalization of the bubble curl: {norm_squared}"
        )
    projection = _load("critical_projection")
    times = _load("critical_temporal")
    short = _load("critical_short_layer")
    space = _load("critical_spatial")
    stages = _load("critical_midpoint")
    meshes = (8, 16, 32)
    steps = (64, 128, 256)
    groups = [(pair, m) for pair in PAIRS for m in meshes]
    if [(r["pair"], int(r["m"])) for r in projection] != groups:
        raise ValueError("Projection study incomplete")
    if [(r["pair"], int(r["m"]), int(r["N"])) for r in times] != [
        (*group, n) for group in groups for n in steps
    ]:
        raise ValueError("Critical time study incomplete")
    for ref, trial in zip(times, short, strict=True):
        if ref["pair"] != trial["pair"]:
            raise ValueError(f"Inconsistent pair in {trial}")
        for key in ("m", "N", "kappa", "tau", "delta"):
            _check(trial, key, float(ref[key]))
        cutoff, end = _prediction_count(trial, 2**-20)
        if cutoff != {64: 2, 128: 5, 256: 13}[int(trial["N"])]:
            raise ValueError(f"Review the short prediction interval in {trial}")
        _check(trial, "layer_end", 2**-20)
        _check(trial, "J", cutoff)
        _check(trial, "t_J", end)
    if [(r["pair"], int(r["N"]), int(r["m_coarse"])) for r in space] != [
        (pair, n, m) for pair in PAIRS for n in steps for m in meshes[:-1]
    ]:
        raise ValueError("Critical spatial study incomplete")
    if [(r["pair"], int(r["N"])) for r in stages] != [
        (pair, n) for pair in PAIRS for n in steps
    ]:
        raise ValueError("Critical midpoint comparisons incomplete")
    stage_lines = []
    same_grid = {(r["pair"], r["N"]): r for r in times if r["m"] == "8"}
    for j, row in enumerate(stages):
        trial = same_grid[row["pair"], row["N"]]
        for field in ("m", "kappa", "tau"):
            _check(row, field, float(trial[field]))
        _check(row, "start", 1 / 8)
        _check(row, "coarse_substeps", 8)
        _check(row, "fine_substeps", 16)
        error, change = float(row["gradient_error"]), float(row["reference_change"])
        if not 0 < change < 0.0134 * error:
            raise ValueError(f"Check the midpoint reference sensitivity in {row}")
        _check(row, "change_ratio", change / error)
        if j % len(steps) == 0:
            if row["gradient_order"]:
                raise ValueError(f"Unexpected first midpoint order in {row}")
        else:
            prev = stages[j - 1]
            _check(
                row,
                "gradient_order",
                log(float(prev["gradient_error"]) / error)
                / log(float(prev["tau"]) / float(row["tau"])),
            )
        line = [
            row["pair"],
            row["N"],
            _sci(row["gradient_error"]),
            _order(row["gradient_order"]),
            _sci(row["reference_change"]),
        ]
        stage_lines.append(" & ".join(line) + r" \\")
    space_lines = []
    for row in projection:
        j = int(row["levels"])
        _check(row, "m", 2**j)
        _check(row, "normalization", float(1 / norm_squared) ** 0.5)
        _check(
            row, "omitted_norm_sq", pi**2 / 6 - sum(1 / n**2 for n in range(1, j + 1))
        )
        if not 0 < float(row["projected_norm_sq"]) <= float(row["retained_norm_sq"]):
            raise ValueError(f"Noncontractive projection {row}")
        if (
            float(row["max_omitted_moment"]) >= 3.45e-20
            or float(row["discrete_divergence"]) >= 1.13e-16
        ):
            raise ValueError(f"Projection diagnostics disagree with paper in {row}")
    for a, b in zip(space[::2], space[1::2], strict=True):
        for r in (a, b):
            _check(r, "m_fine", 2 * int(r["m_coarse"]))
            _check(r, "kappa", 5)
            if r["time_change"]:
                ratio = float(r["time_change"]) / float(r["velocity_difference"])
                _check(r, "time_change_ratio", ratio)
                if r["N"] == "256" and ratio >= 1.125e-3:
                    raise ValueError("Time sensitivity exceeds value in manuscript")
        _check(
            b,
            "spatial_difference_order",
            log2(float(a["velocity_difference"]) / float(b["velocity_difference"])),
        )
        if a["N"] == "256":
            line = [
                a["pair"],
                _sci(a["velocity_difference"]),
                _sci(b["velocity_difference"]),
                _order(b["spatial_difference_order"]),
            ]
            space_lines.append(" & ".join(line) + r" \\")
    return {
        "critical-time": _critical_time_rows(times),
        "critical-short": _critical_time_rows(short),
        "critical-space": "\n".join(space_lines) + "\n",
        "critical-midpoint": "\n".join(stage_lines) + "\n",
    }


def main() -> None:
    """Regenerate table rows or fail if a checked-in copy is out of date."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    tables = {name: _table(name) for name in STUDIES}
    tables.update(_critical_tables())
    for name, content in tables.items():
        path = ROOT / "tables" / f"tab-{name}.tex"
        if args.check:
            if path.read_text(encoding="utf-8") != content:
                raise SystemExit(f"{path} is stale. Run just tables.")
        else:
            path.write_text(content, encoding="utf-8")
        print(f"{name}  {len(content.splitlines())} displayed rows")


if __name__ == "__main__":
    main()
