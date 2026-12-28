#!/usr/bin/env python3
"""Regenerate the archived experiment tables without running simulations."""

import argparse
import csv
import math
import re
from collections.abc import Iterable
from dataclasses import dataclass
from decimal import Decimal
from pathlib import Path

TABLE_DIR = Path(__file__).resolve().parents[1] / "tables"
RESULTS_DIR = TABLE_DIR.parents[1] / "GradedCNSAV" / "results"
Row = dict[str, str]
Column = str | tuple[str, int | str]
NUMERAL = re.compile(r"(-?)(\d+)(?:\.(\d+))?(?:e(-?)(\d+))?")


@dataclass(frozen=True)
class Table:
    """A table's source label, displayed headers, rows, and caption."""

    label: str
    headers: tuple[str, ...]
    rows: tuple[tuple[str, ...], ...]
    caption: str


def read_csv(results_dir: Path, name: str) -> list[Row]:
    """Read rows in their archived order without modifying the CSV file."""
    with (results_dir / f"{name}.csv").open(encoding="utf-8", newline="") as file:
        return list(csv.DictReader(file))


def typst_round(number: float, digits: int) -> float:
    """Round a scaled binary float to nearest, breaking ties away from zero."""
    scale = 10.0**digits
    fraction, whole = math.modf(number * scale)
    if abs(fraction) >= 0.5:
        whole += math.copysign(1, fraction)
    return whole / scale


def float_text(number: float) -> str:
    """Display a rounded float in fixed notation without trailing zeros."""
    if number == 0:
        return "0"
    fixed = format(Decimal(str(number)), "f")
    return fixed.rstrip("0").rstrip(".") if "." in fixed else fixed


def dec(value: str, digits: int = 4) -> str:
    """Match Typst decimal formatting, with a TeX em dash for missing values."""
    return "{---}" if value == "" else float_text(typst_round(float(value), digits))


def sci(value: str) -> str:
    """Match Typst's rounded mantissa and exponent as a siunitx number."""
    if value == "":
        return "{---}"
    number = float(value)
    if number == 0:
        return "0"
    exponent = math.floor(math.log10(abs(number)))
    mantissa = typst_round(number / 10.0**exponent, 3)
    if abs(mantissa) >= 10:
        mantissa /= 10
        exponent += 1
    return f"{float_text(mantissa)}e{exponent}"


def formatted_value(row: Row, column: Column) -> str:
    """Select one archived field and apply its prescribed display format."""
    if isinstance(column, str):
        return row[column]
    key, precision = column
    if precision == "sci":
        return sci(row[key])
    if isinstance(precision, int):
        return dec(row[key], precision)
    raise ValueError(f"Unrecognized display format: {precision}")


def make_table(
    label: str,
    headers: tuple[str, ...],
    records: Iterable[Row],
    columns: tuple[Column, ...],
    caption: str,
) -> Table:
    """Apply the specified field order and rounding to selected CSV records."""
    rows = tuple(tuple(formatted_value(row, col) for col in columns) for row in records)
    return Table(label, headers, rows, caption)


def read_tables(results_dir: Path) -> tuple[Table, ...]:
    """Reproduce all thirteen numerical tables from their archived CSV inputs."""
    temporal = make_table(
        "tab-numerical-time",
        (
            "Pair",
            "$m$",
            "$N$",
            r"$\tau$",
            "$q$",
            "$E_u^T$",
            r"$E_u^{\max}$",
            "$q_u$",
            r"$E_S^{\max}$",
            "$q_S$",
        ),
        (row for row in read_csv(results_dir, "temporal") if row["kappa"] == "5"),
        (
            "pair",
            "m",
            "N",
            ("tau", 5),
            "q",
            ("Ev_final", "sci"),
            ("Ev_max", "sci"),
            ("order_v", 3),
            ("Es_max", "sci"),
            ("order_s", 3),
        ),
        r"Temporal refinement at $\kappa=5$. The reported convergence orders are based on "
        r"the maximum nodal errors, with $q$ reference substeps per trial interval.",
    )
    grading = make_table(
        "tab-numerical-grading",
        (
            "Pair",
            r"$\kappa$",
            r"$\tau$",
            r"$E_u^{\max}$",
            "Fitted $q_u$",
            r"$E_S^{\max}$",
        ),
        read_csv(results_dir, "grading_fits"),
        (
            "pair",
            "kappa",
            ("tau", 6),
            ("Ev_max", "sci"),
            ("fitted_order_v", 4),
            ("Es_max", "sci"),
        ),
        r"Effect of the grading parameter $\kappa$ at $m=32$. Errors are reported at "
        r"$N=256$, and least-squares slopes are fitted over $N=32,64,128,256$.",
    )
    spatial_screen = make_table(
        "tab-numerical-screen",
        (
            "$t_*$",
            "$m$",
            r"$m_{\mathrm{ref}}$",
            "$N$",
            "Mesh difference",
            "Trial change",
            "Reference change",
        ),
        (row for row in read_csv(results_dir, "spatial_screen") if row["N"] == "64"),
        (
            "time",
            "m",
            "m_ref",
            "N",
            ("coarse_fine_difference", "sci"),
            ("time_change", "sci"),
            ("reference_time_change", "sci"),
        ),
        r"Late-time spatial resolution screening for TH. The final two columns compare "
        r"$N=32$ and $N=64$ on the trial and reference meshes.",
    )
    spatial = make_table(
        "tab-numerical-space",
        (
            "$t_*$",
            "$m$",
            "$h$",
            "$N$",
            "$q$",
            r"$m_{\mathrm{ref}}$",
            r"$p_{\mathrm{ref}}$",
            "$E_x$",
            "$q_x$",
        ),
        read_csv(results_dir, "space_2_4_8_16"),
        ("t", "m", ("h", 5), "N", "q", "mref", "pref", ("Ev", "sci"), ("order", 4)),
        r"Spatial $L^2$ velocity differences and convergence orders at $t_*=1/40$ and "
        r"$t_*=1/20$ for TH, using degree-$p_{\mathrm{ref}}$ reference solutions "
        r"on $m_{\mathrm{ref}}=16$.",
    )
    energy = make_table(
        "tab-numerical-energy",
        ("Pair", r"$\kappa$", "$N$", r"$\tau$", r"$\eta_E$", r"$\eta_C$", "$G_+$"),
        (row for row in read_csv(results_dir, "energy") if row["N"] == "8"),
        (
            "pair",
            "kappa",
            "N",
            ("tau", 5),
            ("eta_E", "sci"),
            ("eta_C", "sci"),
            ("Gplus", "sci"),
        ),
        r"Modified-energy dissipation diagnostics at $m=16$ and $N=8$.",
    )

    sweep = read_csv(results_dir, "coupling")
    steps = ("4", "8", "16", "32", "64")
    coupling_rows = []
    for pair in ("TH", "SV"):
        for mesh in ("16", "32", "64"):
            group = [row for row in sweep if row["pair"] == pair and row["m"] == mesh]
            # Typst takes the rows in archive order and assigns the five fixed N headers.
            if tuple(row["N"] for row in group) != steps:
                raise ValueError(
                    f"Unexpected time steps in coupling.csv for {pair}, m={mesh}"
                )
            coupling_rows.append((pair, mesh, *(sci(row["Ev_max"]) for row in group)))
    coupling = Table(
        "tab-numerical-coupling",
        ("Pair", "$m$", *(f"$N={step}$" for step in steps)),
        tuple(coupling_rows),
        r"Maximum nodal velocity errors under independent spatial and temporal "
        r"refinement ($\kappa=5$).",
    )

    strong = make_table(
        "tab-numerical-strong",
        ("Pair", "$m$", "$N$", r"$\tau$", "$M_1$", r"$M_\infty$", "$J_t$", "$J_A$"),
        read_csv(results_dir, "strong_16_32_64"),
        (
            "pair",
            "m",
            "N",
            ("tau", 5),
            ("M1", 6),
            ("M_inf", "sci"),
            ("J_t", 7),
            ("J_A", 7),
        ),
        r"Strong-stability diagnostics along $N=4m$ at $\kappa=5$. The sampled "
        r"$L^\infty$ diagnostics use nested barycentric lattices refined until two "
        r"successive relative changes in the squared maximum fall below $10^{-3}$.",
    )
    history = make_table(
        "tab-numerical-history",
        (
            "Pair",
            "$m$",
            "$N$",
            r"$\Lambda_h$",
            r"$\hat{\Gamma}_h^{\mathrm{samp}}$",
            "$I_h$",
        ),
        (
            row
            for row in read_csv(results_dir, "history")
            if int(row["N"]) == 4 * int(row["m"])
        ),
        (
            "pair",
            "m",
            "N",
            ("Lambda_h", "sci"),
            ("Gamma_hat_h", "sci"),
            ("delta_G1_sq", "sci"),
        ),
        r"History diagnostics and weighted initial load for the configurations in "
        r"\cref{tab-numerical-strong}. The predictor maxima are sampled.",
    )
    rough = make_table(
        "tab-rough",
        (
            "Pair",
            "$m$",
            r"$\norm{\Ph u_0}_1$",
            r"$\norm{\Ph u_0}_{L^\infty}$",
            r"$\norm{G_1}$",
            "$I_h$",
            r"$\mathcal{S}_N$",
        ),
        (
            row
            for row in read_csv(results_dir, "rough_initial")
            if row["initial_degree"] == "48"
        ),
        (
            "pair",
            "m",
            ("u0_h1", 4),
            ("u0_linf_sample", 4),
            ("G1_l2", 4),
            ("delta_G1_sq", "sci"),
            ("strong_sum", 4),
        ),
        r"Initial-load diagnostics for the unbounded velocity $u_0\in\dot{\bX}$ "
        r"at $N=12$, $\kappa=5$, computed with degree-48 initial quadrature. The "
        r"$L^\infty$ column reports the maximum velocity magnitude sampled on "
        r"nested barycentric lattices.",
    )
    singular = make_table(
        "tab-singular",
        (
            "Pair",
            "$N$",
            "$q$",
            r"$E_u^{\max}$",
            "Order",
            r"$E_S^{\max}$",
            "Order",
            r"$\eta_E$",
        ),
        read_csv(results_dir, "singular_TH") + read_csv(results_dir, "singular_SV"),
        (
            "pair",
            "N",
            "q",
            ("Ev_max", "sci"),
            ("order_v", 4),
            ("Es_max", "sci"),
            ("order_s", 4),
            ("eta_E", "sci"),
        ),
        r"Maximum nodal errors and work-corrected energy residuals for the singular "
        r"forcing $f(t)=t^{-1/4}g$ ($m=4$, $\kappa=5$).",
    )
    forced = make_table(
        "tab-forced",
        (
            "Pair",
            "$N$",
            r"$E_u^{\max}$",
            "Order",
            r"$E_S^{\max}$",
            "Order",
            r"$\abs{W_h-W}$",
            r"$\eta_E$",
        ),
        read_csv(results_dir, "forced_study"),
        (
            "pair",
            "N",
            ("Ev_max", "sci"),
            ("order_v", 4),
            ("Es_max", "sci"),
            ("order_s", 4),
            ("work_error", "sci"),
            ("eta_E", "sci"),
        ),
        r"Maximum nodal errors against the exact dual-load solution, discrete work "
        r"errors, and work-corrected energy residuals ($m=6$, $\kappa=5$).",
    )

    pressure_rows = read_csv(results_dir, "pressure")
    pressure = tuple(
        make_table(
            f"tab-pressure-{study}",
            (
                "Pair",
                f"${axis}$",
                "$E_p$",
                "Order",
                "$E_I$",
                "Order",
                "$E_M$",
                "Order",
                r"$E_u^{\max}$",
            ),
            (row for row in pressure_rows if row["study"] == study),
            (
                "pair",
                axis,
                ("mean_error", "sci"),
                ("mean_order", 4),
                ("primitive_error", "sci"),
                ("primitive_order", 4),
                ("mid_error", "sci"),
                ("mid_order", 4),
                ("max_velocity_error", "sci"),
            ),
            caption,
        )
        for study, axis, caption in (
            (
                "time",
                "N",
                (
                    r"Temporal pressure errors on $m=6$ for the exact nonzero "
                    r"velocity with singular affine pressure."
                ),
            ),
            (
                "space",
                "m",
                (
                    r"Spatial pressure errors and spurious velocity response to "
                    r"a pure gradient force ($N=16$)."
                ),
            ),
        )
    )

    return (
        temporal,
        grading,
        spatial_screen,
        spatial,
        energy,
        coupling,
        strong,
        history,
        rough,
        singular,
        forced,
        *pressure,
    )


def read_overview(results_dir: Path) -> Table:
    """Select the four finest temporal-refinement runs for the main paper."""
    records = [
        row
        for row in read_csv(results_dir, "temporal")
        if row["kappa"] == "5"
        and row["N"] == "256"
        and row["m"] in ("32", "64")
        and row["pair"] in ("TH", "SV")
    ]
    pairs_and_meshes = {(row["pair"], row["m"]) for row in records}
    if len(records) != 4 or len(pairs_and_meshes) != 4:
        raise ValueError("temporal.csv must contain one finest run per pair and mesh")
    return make_table(
        "tab-overview",
        ("Pair", "$m$", r"$E_u^{\max}$", "$q_u$", r"$E_S^{\max}$", "$q_S$"),
        records,
        (
            "pair",
            "m",
            ("Ev_max", "sci"),
            ("order_v", 4),
            ("Es_max", "sci"),
            ("order_s", 4),
        ),
        r"Errors are maxima over all time nodes for $N=256$ steps and grading exponent "
        r"$\kappa=5$. Orders use the actual largest steps at $N=128$ and $N=256$.",
    )


def column_spec(cells: tuple[str, ...]) -> str:
    """Reserve enough siunitx width for each component of the widest number."""
    numbers = [NUMERAL.fullmatch(cell) for cell in cells if cell != "{---}"]
    if not numbers or any(match is None for match in numbers):
        return "l"
    parts = [match.groups() for match in numbers]
    sign = "-" if any(part[0] for part in parts) else ""
    integer = max(len(part[1]) for part in parts)
    fractional = max(len(part[2] or "") for part in parts)
    exponential = max(len(part[4] or "") for part in parts)
    if not sign and fractional == 0 and exponential == 0:
        return "r"
    model = f"{sign}{integer}.{fractional}"
    if exponential:
        exponent_sign = "-" if any(part[3] for part in parts) else ""
        model += f"e{exponent_sign}{exponential}"
    return f"S[table-format={model}]"


def render_table(table: Table) -> str:
    """Produce a static LaTeX float with booktabs rules and aligned cells."""
    columns = tuple(zip(*table.rows, strict=True))
    if len(columns) != len(table.headers):
        raise ValueError(f"Wrong column count for {table.label}")
    spec = " ".join(column_spec(cells) for cells in columns)
    # Braces keep a header's text or math outside siunitx number parsing.
    header = " & ".join(f"{{{cell}}}" for cell in table.headers)
    body = "".join("  " + " & ".join(row) + r" \\" + "\n" for row in table.rows)
    return (
        "% Generated by scripts/generate_tables.py from the archived CSV files.\n"
        "\\begin{table}[!htbp]\n"
        "\\centering\n"
        f"\\caption{{{table.caption.removesuffix('.')}}}\\label{{{table.label}}}\n"
        "\\setlength{\\tabcolsep}{3pt}\n"
        "\\sisetup{group-digits=none}\n"
        f"\\begin{{tabular}}{{@{{}} {spec} @{{}}}}\n"
        "\\toprule\n"
        f"  {header} \\\\\n"
        "\\midrule\n"
        f"{body}"
        "\\bottomrule\n"
        "\\end{tabular}\n"
        "\\end{table}\n"
    )


def main() -> None:
    """Generate tables in place, or check the existing outputs for exact drift."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--results-dir", type=Path, default=RESULTS_DIR)
    parser.add_argument("--output-dir", type=Path, default=TABLE_DIR)
    parser.add_argument(
        "--check", action="store_true", help="verify without writing files"
    )
    args = parser.parse_args()
    tables = (*read_tables(args.results_dir), read_overview(args.results_dir))
    if not args.check:
        args.output_dir.mkdir(parents=True, exist_ok=True)
    for table in tables:
        destination = args.output_dir / f"{table.label}.tex"
        rendered = render_table(table)
        if args.check:
            if (
                not destination.is_file()
                or destination.read_text(encoding="utf-8") != rendered
            ):
                parser.exit(1, f"Out of date: {destination}\n")
        else:
            destination.write_text(rendered, encoding="utf-8")


if __name__ == "__main__":
    main()
