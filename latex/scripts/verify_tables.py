#!/usr/bin/env python3
"""Verify the numerical tables against archived CSV files and the Typst PDF."""

from __future__ import annotations

import argparse
import csv
import re
import subprocess
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from decimal import ROUND_HALF_UP, Decimal
from itertools import chain, pairwise
from pathlib import Path

PROJECT = Path(__file__).resolve().parents[1]
BASELINE = PROJECT.parent
NUMBER = r"[+-]?(?:[0-9]+(?:\.[0-9]+)?|\.[0-9]+)"
NUMERIC_TABLES = (
    ("tab-numerical-time", "Temporal refinement"),
    ("tab-numerical-grading", "Effect of the grading parameter"),
    ("tab-numerical-screen", "Late-time spatial resolution screening"),
    ("tab-numerical-space", "Spatial"),
    ("tab-numerical-energy", "Modified-energy dissipation diagnostics"),
    ("tab-numerical-coupling", "Maximum nodal velocity errors under"),
    ("tab-numerical-strong", "Strong-stability diagnostics"),
    ("tab-numerical-history", "History diagnostics and weighted initial load"),
    ("tab-rough", "Initial-load diagnostics"),
    ("tab-singular", "Maximum nodal errors and work-corrected"),
    ("tab-forced", "Maximum nodal errors against the exact dual-load solution"),
    ("tab-pressure-time", "Temporal pressure errors"),
    ("tab-pressure-space", "Spatial pressure errors"),
)
UNLABELLED_PAIR = {"tab-numerical-screen", "tab-numerical-space"}
OVERVIEW_LABEL = "tab-overview"
OVERVIEW_CAPTION = "Errors are maxima over all time nodes"
OVERVIEW_FIELDS = "pair m Ev_max:s order_v:{digits} Es_max:s order_s:{digits}"


@dataclass(frozen=True)
class Word:
    """A Poppler word and its bounding box in points from the page origin."""

    value: str
    left: float
    top: float
    right: float
    bottom: float

    @property
    def center_y(self) -> float:
        """Return the vertical midpoint of the text bounding box."""
        return (self.top + self.bottom) / 2


def read_csv(filename: str) -> list[dict[str, str]]:
    """Read the named archival CSV without modifying the results directory."""
    with (BASELINE / "GradedCNSAV/results" / (filename + ".csv")).open(
        newline="", encoding="utf-8"
    ) as stream:
        return list(csv.DictReader(stream))


def decimal_text(value: Decimal) -> str:
    """Render a decimal without padding, exponents, or negative zero."""
    if not value:
        return "0"
    return format(value.normalize(), "f")


def rounding(value: Decimal, digits: int) -> Decimal:
    """Round to the requested decimal place using the source's tie rule."""
    return value.quantize(Decimal(1).scaleb(-digits), rounding=ROUND_HALF_UP)


def from_csv(row: dict[str, str], spec: str) -> tuple[str, ...]:
    """Apply raw, fixed-place or mantissa/exponent formatting to named fields."""
    cells = []
    for field in spec.split():
        name, _, style = field.partition(":")
        raw = row[name]
        if not style:
            cells.append(raw)
        elif not raw:
            cells.append("—")
        elif style == "s":
            value = Decimal(raw)
            if not value:
                cells.append("0")
                continue
            exponent = value.adjusted()
            mantissa = rounding(value.scaleb(-exponent), 3)
            if abs(mantissa) >= 10:
                exponent += 1
                mantissa /= 10
            cells.append(f"{decimal_text(mantissa)}e{exponent}")
        else:
            cells.append(decimal_text(rounding(Decimal(raw), int(style))))
    return tuple(cells)


def csv_tables() -> dict[str, list[tuple[str, ...]]]:
    """Evaluate the row selection and column order in the Typst source."""
    temporal = (r for r in read_csv("temporal") if r["kappa"] == "5")
    screen = (r for r in read_csv("spatial_screen") if r["N"] == "64")
    energy = (r for r in read_csv("energy") if r["N"] == "8")
    history = (r for r in read_csv("history") if int(r["N"]) == 4 * int(r["m"]))
    rough = (r for r in read_csv("rough_initial") if r["initial_degree"] == "48")
    singular = chain(read_csv("singular_TH"), read_csv("singular_SV"))
    pressure = read_csv("pressure")
    specifications = (
        (temporal, "pair m N tau:5 q Ev_final:s Ev_max:s order_v:3 Es_max:s order_s:3"),
        (
            read_csv("grading_fits"),
            "pair kappa tau:6 Ev_max:s fitted_order_v:4 Es_max:s",
        ),
        (
            screen,
            "time m m_ref N coarse_fine_difference:s time_change:s reference_time_change:s",
        ),
        (read_csv("space_2_4_8_16"), "t m h:5 N q mref pref Ev:s order:4"),
        (energy, "pair kappa N tau:5 eta_E:s eta_C:s Gplus:s"),
        None,  # The coupling table pivots the CSV records into five N columns.
        (read_csv("strong_16_32_64"), "pair m N tau:5 M1:6 M_inf:s J_t:7 J_A:7"),
        (history, "pair m N Lambda_h:s Gamma_hat_h:s delta_G1_sq:s"),
        (rough, "pair m u0_h1:4 u0_linf_sample:4 G1_l2:4 delta_G1_sq:s strong_sum:4"),
        (singular, "pair N q Ev_max:s order_v:4 Es_max:s order_s:4 eta_E:s"),
        (
            read_csv("forced_study"),
            "pair N Ev_max:s order_v:4 Es_max:s order_s:4 work_error:s eta_E:s",
        ),
        *(
            (
                [row for row in pressure if row["study"] == study],
                (
                    f"pair {key} mean_error:s mean_order:4 primitive_error:s primitive_order:4 "
                    "mid_error:s mid_order:4 max_velocity_error:s"
                ),
            )
            for study, key in (("time", "N"), ("space", "m"))
        ),
    )
    coupling = read_csv("coupling")
    tables = {}
    for (label, _), spec in zip(NUMERIC_TABLES, specifications, strict=True):
        if spec is not None:
            rows, fields = spec
            tables[label] = [from_csv(row, fields) for row in rows]
            continue
        pivot = []
        for pair in ("TH", "SV"):
            for mesh in ("16", "32", "64"):
                matches = [r for r in coupling if (r["pair"], r["m"]) == (pair, mesh)]
                if [r["N"] for r in matches] != ["4", "8", "16", "32", "64"]:
                    raise ValueError(
                        f"Unexpected order of coupling data columns for {pair}, m={mesh}"
                    )
                pivot.append(
                    (pair, mesh, *(from_csv(r, "Ev_max:s")[0] for r in matches))
                )
        tables[label] = pivot
    return tables


def csv_overview(digits: int) -> list[tuple[str, ...]]:
    """Read the finest temporal rows for TH and SV at the two published meshes."""
    selected = [
        row
        for row in read_csv("temporal")
        if row["kappa"] == "5" and row["N"] == "256" and row["m"] in {"32", "64"}
    ]
    keys = [(row["pair"], row["m"]) for row in selected]
    if keys != [("TH", "32"), ("TH", "64"), ("SV", "32"), ("SV", "64")]:
        raise ValueError(f"Unexpected archived rows for {OVERVIEW_LABEL}: {keys!r}")
    return [from_csv(row, OVERVIEW_FIELDS.format(digits=digits)) for row in selected]


def overview_in_typst(rows: list[tuple[str, ...]]) -> list[tuple[str, ...]]:
    """Project pair, mesh, maxima and orders from Typst's temporal study."""
    return [
        (pair, mesh, max_velocity, velocity_order, max_scalar, scalar_order)
        for (
            pair,
            mesh,
            steps,
            _step,
            _reference_steps,
            _final_velocity,
            max_velocity,
            velocity_order,
            max_scalar,
            scalar_order,
        ) in rows
        if steps == "256" and mesh in {"32", "64"}
    ]


def tex_rows(label: str) -> list[tuple[str, ...]]:
    """Read the data cells verbatim between the two booktabs body rules."""
    table = (PROJECT / "tables" / (label + ".tex")).read_text(encoding="utf-8")
    before, separator, body = table.partition(r"\midrule")
    body, end, _ = body.partition(r"\bottomrule")
    if not (separator and end) or rf"\label{{{label}}}" not in before:
        raise ValueError(f"{label}: missing table label or booktabs body rules")
    rows = []
    for line in body.splitlines():
        line = line.partition("%")[0].strip()
        if not line:
            continue
        if not line.endswith(r"\\"):
            raise ValueError(f"{label}: expected one data row per line, found {line!r}")
        cells = [cell.strip() for cell in line[:-2].split("&")]
        rows.append(tuple("—" if cell in ("{---}", "---") else cell for cell in cells))
    return rows


def pdf_pages(filename: Path) -> list[list[list[Word]]]:
    """Extract PDF words and group them into physical lines on each page."""
    output = subprocess.check_output(["pdftotext", "-bbox", str(filename), "-"])
    document = ET.fromstring(output)
    pages = []
    for page in document.findall(".//{*}page"):
        words = [
            Word(
                (element.text or "").replace("−", "-"),
                *(
                    float(element.attrib[edge])
                    for edge in ("xMin", "yMin", "xMax", "yMax")
                ),
            )
            for element in page.findall("{*}word")
        ]
        width = float(page.attrib["width"])
        height = float(page.attrib["height"])
        for word in words:
            if not (
                -0.5 <= word.left <= word.right <= width + 0.5
                and -0.5 <= word.top <= word.bottom <= height + 0.5
            ):
                raise ValueError(
                    f"{filename.name}, page {len(pages) + 1}: text outside the page {word}"
                )
        lines = []
        for word in sorted(words, key=lambda w: w.center_y):
            # Both print fonts put scientific superscripts within 4 pt of
            # the row's midpoint. Adjacent baselines are over 9 pt apart.
            if not lines or word.center_y - lines[-1][0].center_y > 4.5:
                lines.append([word])
            else:
                lines[-1].append(word)
        pages.append([sorted(line, key=lambda w: w.left) for line in lines])
    return pages


def row_start(line: list[Word], label: str) -> bool:
    """Recognize the first two columns of a numerical data row."""
    if len(line) < 2 or re.fullmatch(r"[0-9]+", line[1].value) is None:
        return False
    if label in UNLABELLED_PAIR:
        return re.fullmatch(NUMBER, line[0].value) is not None
    return line[0].value in {"TH", "SV"}


def pdf_cells(line: list[Word]) -> tuple[str, ...]:
    """Join scientific mantissa, multiplication sign, base, and exponent."""
    for left, right in pairwise(line):
        if left.right > right.left + 0.5:
            raise ValueError(f"Overlapping table text {left.value!r}, {right.value!r}")
    cells = []
    index = 0
    while index < len(line):
        token = line[index].value
        if index + 1 < len(line) and line[index + 1].value == "×":
            if not (
                re.fullmatch(NUMBER, token)
                and index + 3 < len(line)
                and line[index + 2].value == "10"
                and re.fullmatch(r"[+-]?[0-9]+", line[index + 3].value)
                and line[index + 3].center_y < line[index + 2].center_y - 1
            ):
                raise ValueError(f"Cannot parse scientific cell near {token!r}")
            cells.append(f"{token}e{int(line[index + 3].value)}")
            index += 4
        elif token in {"TH", "SV", "—"} or re.fullmatch(NUMBER, token):
            cells.append(token)
            index += 1
        else:
            raise ValueError(f"Unexpected numerical table text {token!r}")
    return tuple(cells)


def pdf_rows(
    pages: list[list[list[Word]]],
    label: str,
    number: str,
    phrase: str,
    *,
    body_above: bool,
) -> tuple[int, list[tuple[str, ...]]]:
    """Locate a numbered caption and read its contiguous numerical table body."""
    # A hyphenated phrase can straddle a line break in the table caption.
    caption_phrase = re.escape(phrase).replace(r"\-", r"-\s*")
    caption_pattern = re.compile(
        rf"^(?i:table) {re.escape(number)}[:.]? {caption_phrase}\b"
    )
    anchors = []
    for page_num, lines in enumerate(pages, start=1):
        for position, line in enumerate(lines):
            words = [word.value for word in line]
            # Poppler can split the OUP small-caps label into two words.
            if words[:2] == ["T", "ABLE"]:
                words = ["TABLE", *words[2:]]
            if len(words) < 2 or words[0].casefold() != "table":
                continue
            # Captions can wrap across several narrow lines.
            next_words = [
                word.value
                for following in lines[position + 1 : position + 3]
                for word in following
            ]
            if caption_pattern.match(" ".join(words + next_words)):
                anchors.append((page_num, lines, position))
    if len(anchors) != 1:
        raise ValueError(
            f"{label}: found {len(anchors)} captions matching table {number}, {phrase!r}"
        )
    page_num, lines, anchor = anchors[0]
    neighbors = list(reversed(lines[:anchor])) if body_above else lines[anchor + 1 :]
    caption_y = lines[anchor][0].center_y
    rows = []
    for line in neighbors:
        if rows and not row_start(line, label):
            break
        # A valid body starts close to its own caption, including multiline captions.
        if not rows and abs(line[0].center_y - caption_y) > 100:
            break
        if row_start(line, label):
            rows.append(pdf_cells(line))
    if body_above:
        rows.reverse()
    return page_num, rows


def check_rows(
    expected: list[tuple[str, ...]], seen: list[tuple[str, ...]], location: str
) -> int:
    """Require every ordered cell, row length, and row count to match."""
    if len(expected) != len(seen):
        raise ValueError(
            f"{location}: expected {len(expected)} rows, found {len(seen)}"
        )
    for row_no, (left, right) in enumerate(zip(expected, seen, strict=True), start=1):
        if len(left) != len(right):
            raise ValueError(
                f"{location}, row {row_no}: expected {len(left)} cells, found {len(right)} in {right!r}"
            )
        for col_no, (wanted, actual) in enumerate(
            zip(left, right, strict=True), start=1
        ):
            if wanted != actual:
                raise ValueError(
                    f"{location}, row {row_no}, column {col_no}: expected {wanted!r}, found {actual!r}"
                )
    return sum(len(row) for row in expected)


def check_compiled(
    compiled: dict[str, tuple[dict[str, str], list[list[list[Word]]]]],
    name: str,
    label: str,
    phrase: str,
    expected: list[tuple[str, ...]],
) -> str:
    """Check the table's document, number, printed page, and all printed cells."""
    if not compiled:
        return ""
    matches = [
        document for document, (labels, _) in compiled.items() if label in labels
    ]
    if matches != [name]:
        raise ValueError(f"{label}: expected in {name} only, found in {matches}")
    labels, pages = compiled[name]
    number = labels[label]
    numbering = r"S[1-9][0-9]*" if name == "supplement" else r"[1-9][0-9]*"
    if re.fullmatch(numbering, number) is None:
        raise ValueError(f"{label}: unexpected table number {number!r} in {name}")
    page, values = pdf_rows(pages, label, number, phrase, body_above=False)
    check_rows(expected, values, f"{name}.pdf, table {number}, page {page}")
    return f" -> {name}.pdf p. {page}, Table {number}"


def verify(
    *, source_only: bool, skip_compiled: bool, compiled_dir: Path, source_pdf: Path
) -> None:
    """Run all applicable cross-checks and print table and cell counts."""
    source_pages = pdf_pages(source_pdf)
    if len(source_pages) != 50:
        raise ValueError(
            f"Expected the 50-page Typst baseline, found {len(source_pages)} pages"
        )
    compiled = {}
    if not (source_only or skip_compiled):
        for name in ("main", "supplement"):
            aux = (compiled_dir / (name + ".aux")).read_text(encoding="utf-8")
            labels = dict(re.findall(r"\\newlabel\{(tab-[\w-]+)\}\{\{([^{}]+)\}", aux))
            compiled[name] = (labels, pdf_pages(compiled_dir / (name + ".pdf")))

    expected = csv_tables()
    row_count = cell_count = 0
    source_tables = {}
    for source_number, (label, phrase) in enumerate(NUMERIC_TABLES, start=2):
        values = expected[label]
        source_page, rows = pdf_rows(
            source_pages, label, str(source_number), phrase, body_above=True
        )
        source_tables[label] = (source_page, rows)
        checked = check_rows(
            values, rows, f"Typst PDF, table {source_number}, page {source_page}"
        )
        if not source_only:
            check_rows(values, tex_rows(label), f"{label}.tex")
        name = "main" if label == "tab-rough" else "supplement"
        compiled_info = check_compiled(compiled, name, label, phrase, values)
        row_count += len(values)
        cell_count += checked
        print(
            f"{label:<22} {len(values):2} rows, {checked:3} cells, Typst p. {source_page}{compiled_info}"
        )
    stages = ["CSV", "Typst PDF"]
    if not source_only:
        stages += ["static LaTeX tables"]
    if compiled:
        stages += ["compiled IMAJNA PDFs"]
    print(
        f"{len(expected)} original tables, {row_count} rows, {cell_count} cells checked against {', '.join(stages)}"
    )

    source_page, temporal = source_tables["tab-numerical-time"]
    overview = csv_overview(digits=4)
    # The original temporal table displays three order decimals, while the
    # main-text overview reports four. Round the raw CSV once per precision.
    cells = check_rows(
        csv_overview(digits=3),
        overview_in_typst(temporal),
        f"Typst PDF, table 2, page {source_page}, overview subset",
    )
    if not source_only:
        check_rows(overview, tex_rows(OVERVIEW_LABEL), f"{OVERVIEW_LABEL}.tex")
    compiled_info = check_compiled(
        compiled, "main", OVERVIEW_LABEL, OVERVIEW_CAPTION, overview
    )
    print(
        f"{OVERVIEW_LABEL:<22} {len(overview):2} rows, {cells:3} cells, "
        f"Typst p. {source_page}, Table 2 subset{compiled_info}"
    )
    if not source_only:
        checked_outputs = (
            "static LaTeX and compiled PDF" if compiled else "static LaTeX"
        )
        print(
            "Overview orders checked to three decimal places against Typst "
            f"and to four decimal places against CSV in the {checked_outputs}."
        )


def main() -> None:
    """Run the verifier, exiting with status 1 on any failed comparison."""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--source-only",
        action="store_true",
        help="Compare CSV with the original PDF only.",
    )
    parser.add_argument(
        "--skip-compiled",
        action="store_true",
        help="Also compare static LaTeX, without rebuilding.",
    )
    parser.add_argument(
        "--compiled-dir",
        type=Path,
        default=PROJECT / ".build",
        help="Path containing both compiled PDFs and AUX files.",
    )
    parser.add_argument(
        "--source-pdf",
        type=Path,
        default=BASELINE / "typst/nonsmooth_cn_sav.pdf",
        help="Use an explicitly archived copy of the 50-page Typst PDF.",
    )
    args = parser.parse_args()
    try:
        verify(
            source_only=args.source_only,
            skip_compiled=args.skip_compiled,
            compiled_dir=args.compiled_dir,
            source_pdf=args.source_pdf,
        )
    except (ValueError, OSError, subprocess.CalledProcessError, ET.ParseError) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
