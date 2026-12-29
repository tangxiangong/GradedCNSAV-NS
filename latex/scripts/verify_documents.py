#!/usr/bin/env python3
"""Audit the current LaTeX and Typst manuscripts and all printed table entries."""

from __future__ import annotations

import csv
import json
import re
import subprocess
import xml.etree.ElementTree as ET
from collections import Counter
from decimal import Decimal
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
TYPST = ROOT.parent / "typst"
DATA = ROOT.parent / "GradedCNSAV" / "results"
ENTRY = TYPST / "nonsmooth_cn_sav.typ"
STATEMENTS = {"theorem": 2, "lemma": 8, "proposition": 2, "proof": 12}
INPUT = re.compile(r"\\input\{([^}]+)\}")
BIB = re.compile(r"\\cite[tp](?:\[[^]]*\])*\{([^}]+)\}")


def require(test: bool, message: str) -> None:
    """Stop on the first mismatch."""
    if not test:
        raise SystemExit(message)


def output(*args: str | Path) -> str:
    """Run a PDF inspection tool and return its output."""
    return subprocess.check_output(args, text=True, encoding="utf-8")


def _read(name: str) -> list[dict[str, str]]:
    with (DATA / f"{name}.csv").open(newline="", encoding="utf-8") as f:
        return list(csv.DictReader(f))


def _reported_orders(tex: str, typ: str) -> None:
    """Compare the order ranges in the prose against unrounded CSV values."""

    def rounded(rows, col, digits):
        values = [float(row[col]) for row in rows if row["N"] == "256"]
        require(len(values) == 6, f"Expected six terminal orders for {col}")
        return [f"{x:.{digits}f}" for x in (min(values), max(values))]

    regular = [
        row for name in ("temporal", "independent", "alternate") for row in _read(name)
    ]
    critical = _read("critical_temporal")
    short = _read("critical_short_layer")
    expected = [
        *rounded(regular, "velocity_order", 3),
        *rounded(regular, "sav_order", 3),
        *rounded(critical, "velocity_change_order", 5),
        *rounded(critical, "nodal_gradient_order", 5),
        *rounded(critical, "sav_order", 4),
        *rounded(short, "sav_order", 3),
    ]
    shared = set(rounded(short, "velocity_change_order", 3))
    shared.update(rounded(short, "nodal_gradient_order", 3))
    require(len(shared) == 1, "Short-interval orders no longer round to one value")
    for name, source in (("LaTeX", tex), ("Typst", typ)):
        ranges = re.findall(r"\$(\d+\.\d+)\$\s+to\s+\$(\d+\.\d+)\$", source)
        actual = [value for endpoints in ranges for value in endpoints]
        require(
            actual == expected, f"{name} order ranges {actual}, expected {expected}"
        )
        require(
            re.findall(r"\$(\d+\.\d+)\$\s+to three\s+decimal places", source)
            == list(shared),
            f"{name} short-interval order mismatch",
        )
    print("Verified six order ranges and the shared short-interval order")


def _sources() -> tuple[str, set[str], set[str]]:
    def expand(path: str) -> str:
        source = (
            (ROOT / path).read_text(encoding="utf-8").split(r"\begin{document}")[-1]
        )
        return INPUT.sub(lambda m: expand(m[1] + ".tex"), source)

    tex = expand("main.tex")

    def expand_typst(path: Path) -> str:
        return re.sub(
            r'#include "([^"]+)"',
            lambda m: expand_typst(path.parent / m[1]),
            path.read_text(encoding="utf-8"),
        )

    typ = expand_typst(ENTRY)
    _reported_orders(tex, typ)
    labels = re.findall(r"\\label\{([\w-]+)\}", tex)
    anchors = re.findall(r"<((?:w|sav)-[\w-]+)>", typ)
    require(len(labels) == len(set(labels)), "Duplicate LaTeX labels")
    require(
        Counter(labels) == Counter(anchors),
        f"Label mismatch {set(labels) ^ set(anchors)}",
    )
    require(
        {
            "w-conv",
            "w-target",
            "w-total",
            "w-rates",
            "w-midpoint-gradient",
            "sav-point-mid",
            "sav-gradient-identity",
            "sav-gradient-consistency",
            "sav-transport-gradient",
            "sav-gradient-load",
            "w-load",
            "w-spatial-rate",
            "w-initial-small",
            "w-weighted-step",
            "sav-power-identity",
            "w-interpolation-test",
            "w-int-high",
            "sav-early-rate",
            "sav-unpredicted",
            "sav-weak-limit",
            "sav-prefix",
            "sav-tail",
            "sav-damping",
            "sav-orthogonal",
            "sav-late-joint",
            "sav-velocity",
            "sav-first-resolvent",
            "w-dilation-projection",
            "w-lift",
            "w-clip",
            "sav-discrete-small",
            "sav-absorb",
            "sav-comparison",
            "w-square",
            "w-space-operator",
            "sav-load-split",
            "w-covariance",
            "w-closure",
            "w-restart",
            "w-continuation",
            "w-nodal-stability",
            "w-critical-data",
            "w-tab-critical-midpoint",
            "w-tab-critical-short",
        }
        <= set(labels),
        "Missing core result",
    )
    counts = Counter(re.findall(r"\\begin\{(theorem|lemma|proposition|proof)\}", tex))
    require(
        counts == STATEMENTS
        and counts == Counter(re.findall(r"#(theorem|lemma|proposition|proof)\[", typ)),
        f"Statement or proof mismatch {counts}",
    )
    for label in re.findall(
        r"\\begin\{(?:lemma|theorem|proposition)\}\\label\{([\w-]+)\}", tex
    ):
        rest = tex.split(r"\label{" + label + "}", 1)[1]
        require(
            re.search(
                r"\\end\{(?:lemma|theorem|proposition)\}\s*\\begin\{proof\}",
                rest.split(r"\end{proof}", 1)[0],
            )
            is not None,
            f"Missing proof of {label}",
        )
    abstract = tex.split(r"\abstract{", 1)[1].split(r"\keywords", 1)[0].strip()
    require(
        "\n\n" not in abstract and not re.search(r"\\(?:cite|[Cc]ref)", abstract),
        "The abstract must stand alone",
    )
    disclosure = (ROOT / "disclosure.tex").read_text().strip()
    require(
        disclosure and disclosure in tex and disclosure in expand("cover-letter.tex"),
        "AI disclosure mismatch",
    )
    keys = set(
        re.findall(
            r"^@\w+\{(\w+),", (ROOT / "references.bib").read_text(), re.MULTILINE
        )
    )
    cites = {key.strip() for group in BIB.findall(tex) for key in group.split(",")}
    typ_cites = set(re.findall(r"(?:@|#cite\(<)([a-zA-Z]\w+(?![\w-]))", typ))
    require(
        cites == keys == typ_cites,
        f"Bibliography mismatch {keys ^ cites}, {keys ^ typ_cites}",
    )
    require(
        r"\bibliographystyle{imajna}" in tex and "../latex/references.bib" in typ,
        "Check bibliography source and style",
    )
    require(
        len(re.findall(r"\\begin\{table\}", tex)) == 7, "Unexpected number of tables"
    )
    print(
        f"Matched {len(labels)} labels, {counts['proof']} proofs and {len(keys)} bibliography records"
    )
    return tex, set(labels), keys


def _expected_rows() -> list[tuple]:
    """Compute displayed values directly from the archived full-precision columns."""

    def sci(x):
        return Decimal(f"{float(x):.3e}")

    def order(x):
        return Decimal(f"{float(x):.3f}") if x else None

    result = []
    for name in ("temporal", "independent", "alternate"):
        for r in _read(name):
            result.append(
                (
                    r["pair"],
                    int(r["N"]),
                    sci(r["tau"]),
                    sci(r["velocity_error"]),
                    order(r["velocity_order"]),
                    sci(r["sav_error"]),
                    order(r["sav_order"]),
                )
            )
    for r in _read("critical_temporal"):
        if r["N"] == "256":
            result.append(
                (
                    r["pair"],
                    int(r["m"]),
                    sci(r["velocity_change"]),
                    order(r["velocity_change_order"]),
                    sci(r["nodal_gradient_change"]),
                    order(r["nodal_gradient_order"]),
                    sci(r["sav_error"]),
                    order(r["sav_order"]),
                )
            )
    for pair in ("TH", "MINI"):
        a, b = [
            r
            for r in _read("critical_spatial")
            if r["N"] == "256" and r["pair"] == pair
        ]
        result.append(
            (
                pair,
                sci(a["velocity_difference"]),
                sci(b["velocity_difference"]),
                order(b["spatial_difference_order"]),
            )
        )
    for row in _read("critical_midpoint"):
        result.append(
            (
                row["pair"],
                int(row["N"]),
                sci(row["gradient_error"]),
                order(row["gradient_order"]),
                sci(row["reference_change"]),
            )
        )
    for r in _read("critical_short_layer"):
        if r["N"] == "256":
            result.append(
                (
                    r["pair"],
                    int(r["m"]),
                    sci(r["velocity_change"]),
                    order(r["velocity_change_order"]),
                    sci(r["nodal_gradient_change"]),
                    order(r["nodal_gradient_order"]),
                    sci(r["sav_error"]),
                    order(r["sav_order"]),
                )
            )
    return result


def _check_rows(path: Path) -> None:
    data = ET.fromstring(output("pdftotext", "-bbox", path, "-"))
    rows = []
    for page in data.findall(".//{*}page"):
        words = sorted(
            (float(w.get("xMin")), float(w.get("yMin")), w.text or "")
            for w in page.findall(".//{*}word")
        )
        for x, y, kind in sorted(words, key=lambda w: w[1]):
            if kind not in {"TH", "MINI"}:
                continue
            line = [
                s.replace("−", "-") for a, b, s in words if a > x and abs(b - y) < 4.4
            ]
            if line.count("×") < 2 or not line[0][0].isdigit():
                continue
            fields = [kind]
            n = 0
            while n < len(line):
                entry = line[n]
                if entry == "—":
                    fields.append(None)
                elif line[n + 1 : n + 3] == ["×", "10"]:
                    fields.append(Decimal(entry).scaleb(int(line[n + 3])))
                    n += 3
                else:
                    fields.append(Decimal(entry))
                n += 1
            rows.append(tuple(fields))
    expected = _expected_rows()
    require(
        len(rows) == len(expected),
        f"{path}: {len(rows)} rows, expected {len(expected)}",
    )
    for i, (actual, want) in enumerate(zip(rows, expected, strict=True)):
        require(actual == want, f"{path}: table row {i + 1} {actual}, expected {want}")
    print(
        f"{path.name}  {len(rows)} table rows and {sum(len(r) - 1 for r in rows)} printed cells checked"
    )


def _check_tex(folder: Path, tex: str, labels: set[str], keys: set[str]) -> None:
    path = folder / "main.pdf"
    log = (folder / "main.log").read_text(errors="replace")
    biblog = (folder / "main.blg").read_text(errors="replace")
    require(
        ("lineno.sty" in log) == (folder == ROOT / ".build"), "Line numbering mismatch"
    )
    for line in (log + "\n" + biblog).splitlines():
        require(
            not re.search(
                r"^!|Warning|[Ee]rror:|LaTeX Error|Missing character|Overfull|undefined references|undefined citations|There (?:was|were) \d+ error message",
                line,
            ),
            f"{path}: {line}",
        )
    aux = (folder / "main.aux").read_text()
    dests = set(re.findall(r'\]\s+"([^"]+)"', output("pdfinfo", "-dests", path)))
    anchors = dict(
        re.findall(
            r"^\\newlabel\{([\w-]+)\}\{\{.*\}\{([\w.:-]+)\}\{\}\}$", aux, re.MULTILINE
        )
    )
    require(
        set(anchors) == labels and set(anchors.values()) <= dests,
        f"Label target mismatch in {path}",
    )
    require(
        {s[5:] for s in dests if s.startswith("cite.")} == keys,
        f"Bibliography link mismatch in {path}",
    )
    for kind, label in re.findall(
        r"\\begin\{(lemma|theorem|proposition)\}\\label\{([\w-]+)\}", tex
    ):
        require(
            anchors[label].startswith(kind + "."),
            f"Incorrect statement link for {label}",
        )
    body = output("pdftotext", "-layout", path, "-")
    require(
        "??" not in body and "IMA Journal of Numerical Analysis" in body,
        f"PDF references in {path}",
    )
    require(body.count("□") == STATEMENTS["proof"], f"Missing proof marker in {path}")
    for command, slanted, straight in (("le", "⩽", "≤"), ("ge", "⩾", "≥")):
        count = len(re.findall(r"\\" + command + r"(?:q(?:slant)?)?(?![A-Za-z])", tex))
        require(
            body.count(slanted) == count and straight not in body,
            f"Check relations in {path}",
        )
    print(
        f"{folder.relative_to(ROOT)}  {body.count(chr(12))} pages, PDF targets resolved"
    )
    _check_rows(path)


def _check_numbering() -> None:
    """Check both native numbering conventions and match all positions within sections."""
    query = """
    {
      let statements = figure.where(kind: "statement")
      let numbered = query(math.equation.where(block: true)) + query(statements)
      numbered.filter(el => el.numbering != none).map(el => {
        let loc = el.location()
        let kind = if el.func() == figure { statements } else { math.equation }
        let n = counter(kind).at(loc).first()
        let group = if el.func() == figure { "statement" } else { "equation" }
        (str(el.label), group, counter(heading).at(loc).first(), n)
      })
    }
    """
    pairs = json.loads(
        output(
            "typst",
            "eval",
            "--root",
            ROOT.parent,
            "--format",
            "json",
            "--in",
            ENTRY,
            query,
        )
    )
    # The original Typst edition numbers equations and statements continuously.
    # The journal restarts both counters at every top-level section.
    totals, within_section, actual = Counter(), Counter(), {}
    for label, group, section, number in pairs:
        require(label not in actual, f"Duplicate numbered Typst label {label}")
        totals[group] += 1
        require(number == totals[group], f"Unexpected Typst counter for {label}")
        within_section[group, section] += 1
        actual[label] = (group, section, within_section[group, section])
    for folder in (ROOT / ".build", ROOT / ".build/nonreview"):
        aux = (folder / "main.aux").read_text(encoding="utf-8")
        expected = {
            label: (
                "equation" if kind == "equation" else "statement",
                int(section),
                int(number),
            )
            for label, section, number, kind in re.findall(
                r"\\newlabel\{([\w-]+)\}\{\{(\d+)\.(\d+)\}.*?\{(equation|lemma|proposition|theorem)\.",
                aux,
            )
        }
        require(
            expected == actual,
            f"Numbering mismatch {expected.items() ^ actual.items()}",
        )
    print(
        f"Verified both numbering conventions for {totals['equation']} equations and {totals['statement']} statements"
    )


def _math_nodes(value):
    """Walk the parsed Typst formula, including nested norms and cases."""
    if isinstance(value, list):
        for child in value:
            yield from _math_nodes(child)
    if isinstance(value, dict):
        yield value
        for child in value.values():
            yield from _math_nodes(child)


def _script_problems(equations: list) -> list[str]:
    """Find function arguments or derivative marks captured by a script."""
    problems = []
    for page, _, body in equations:
        for node in _math_nodes(body):
            if node.get("func") == "frac":
                # A top-level comma here loses the parentheses of an inner product.
                parts = node["num"].get("children", [])
                if any(part.get("text") == "," for part in parts):
                    problems.append(f"p. {page} ungrouped numerator")
            if node.get("func") != "attach":
                continue
            for side in ("b", "t"):
                script = node.get(side, {})
                while script.get("func") == "attach":
                    if script.get("tr", {}).get("func") == "primes":
                        problems.append(f"p. {page} derivative on a script")
                    script = script["base"]
                parts = script.get("children", [])
                # In this article u_h(t) denotes evaluation of u_h. In Typst
                # the unspaced spelling puts the entire h(t) in the subscript.
                if (
                    len(parts) >= 2
                    and parts[0].get("func") == "symbol"
                    and parts[1].get("func") == "lr"
                ):
                    problems.append(
                        f"p. {page} argument attached to {parts[0]['text']}"
                    )
    return problems


def _check_math_scripts() -> None:
    """Inspect inline and display math after Typst expands the manuscript."""
    # Check the parser against the original ambiguous forms as well as
    # their corrected versions before trusting a clean manuscript.
    samples = """
    (
      $u_h(t)$, $u_h (t)$,
      $integral_0^T(t/T)^(-alpha) dif t$, $integral_0^T (t/T)^(-alpha) dif t$,
      $E_h'(s)$, $E'_h (s)$,
      $(v_h,w_h)/norm(nabla w_h)$, $((v_h,w_h))/norm(nabla w_h)$,
    ).map(el => (1, false, el.body))
    """
    examples = json.loads(output("typst", "eval", "--format", "json", samples))
    require(
        [len(_script_problems([item])) for item in examples] == [1, 0] * 4,
        "Typst did not distinguish the incorrect and corrected math samples",
    )
    equations = json.loads(
        output(
            "typst",
            "eval",
            "--root",
            ROOT.parent,
            "--format",
            "json",
            "--in",
            ENTRY,
            "query(math.equation).map(el => (el.location().page(),el.block,el.body))",
        )
    )
    require(
        any(e[1] for e in equations) and any(not e[1] for e in equations),
        "Missing display or inline math in the Typst query",
    )
    problems = _script_problems(equations)
    require(not problems, f"Check Typst math grouping {problems[:10]}")
    print(f"Checked script grouping in {len(equations)} Typst math expressions")


def main() -> None:
    """Audit the printed versions after building review, clean and Typst layouts."""
    tex, labels, keys = _sources()
    for folder in (ROOT / ".build", ROOT / ".build/nonreview"):
        _check_tex(folder, tex, labels, keys)
    _check_numbering()
    _check_math_scripts()
    for folder, name in ((".build", "main.pdf"), (".build", "cover-letter.pdf")):
        require(
            (ROOT / folder / name).read_bytes() == (ROOT / name).read_bytes(),
            f"Stale copy of {name}",
        )
    typ_pdf = ENTRY.with_suffix(".pdf")
    require(
        "??" not in output("pdftotext", "-layout", typ_pdf, "-"),
        "Unresolved reference in Typst PDF",
    )
    _check_rows(typ_pdf)


if __name__ == "__main__":
    main()
