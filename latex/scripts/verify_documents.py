#!/usr/bin/env python3
"""Audit the IMAJNA sources, bibliography, and links of both compiled editions."""

from __future__ import annotations

import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
BUILD = ROOT / ".build"
DOCS = ("main", "supplement")
CORE = {
    "thm-original",
    "thm-main",
    "thm-rough",
    "thm-ball",
    "thm-forced",
    "thm-press-window",
    "thm-press-mean",
    "thm-press-time",
}


def require(condition: bool, message: str) -> None:
    """Stop the audit with a diagnostic on a failed check."""
    if not condition:
        raise SystemExit(message)


def read_document(file: str) -> str:
    """Expand section and table inputs in reading order, excluding the preamble."""
    source = (ROOT / file).read_text(encoding="utf-8")
    source = source.split(r"\begin{document}")[-1]
    source = re.sub(r"(?<!\\)%[^\n]*", "", source)
    return re.sub(
        r"\\input\{([^{}]+)\}", lambda m: read_document(m[1] + ".tex"), source
    )


def referenced_labels(text: str) -> list[str]:
    """Collect individual cleveref targets, including both ends of ranges."""
    groups = re.findall(r"\\[Cc]ref(?:range)?\{([^{}]+)\}(?:\{([\w-]+)\})?", text)
    return [
        k.strip()
        for pair in groups
        for group in pair
        if group
        for k in group.split(",")
    ]


def check_sources(docs: dict[str, str]) -> set[str]:
    """Compare source labels and DOI assignments with the Typst manuscript."""
    source = (ROOT.parent / "typst/nonsmooth_cn_sav.typ").read_text(encoding="utf-8")
    original = set(re.findall(r"<([a-zA-Z][\w-]+)>", source))
    labels = re.findall(r"\\label\{([\w-]+)\}", "\n".join(docs.values()))
    require(len(labels) == len(set(labels)), "Duplicate IMAJNA labels")
    require(
        len(original) == 199 and original <= set(labels),
        f"Missing labels: {original - set(labels)}",
    )
    for doc, body in docs.items():
        missing = set(referenced_labels(body)) - set(labels)
        require(not missing, f"{doc}: missing references {missing}")
        counts = tuple(
            body.count(r"\begin{" + kind + "}")
            for kind in ("theorem", "lemma", "proposition", "proof")
        )
        require(
            counts == ((8, 4, 4, 16) if doc == "main" else (1, 0, 1, 2)),
            f"{doc}: unexpected statement/proof counts {counts}",
        )
    main = docs["main"]
    require(
        CORE == set(re.findall(r"\\label\{(thm-[\w-]+)\}", main)),
        "Core theorem placement changed",
    )
    supplement_labels = set(re.findall(r"\\label\{([\w-]+)\}", docs["supplement"]))
    for kind, block in re.findall(
        r"\\begin\{(theorem|lemma|proposition|proof)\}(.*?)\\end\{\1\}", main, re.DOTALL
    ):
        external = supplement_labels.intersection(referenced_labels(block))
        require(
            not external,
            f"Main {kind} refers to supplementary material: {sorted(external)}",
        )
    strong = main.split(r"\label{sec-strong}")[1].split(r"\label{sec-force}")[0]
    require(
        not any(k.startswith("hist-") for k in referenced_labels(strong)),
        "Strong stability proof relies on S2",
    )
    for key in ("strong-load", "H1-recurrence", "velocity-time", "time-differences"):
        require(
            "main-hist-" + key in referenced_labels(strong),
            f"Missing local {key} estimate",
        )
    for key in ("lem-discrete", "lem-smoothing", "lem-spatial"):
        after = main.split(r"\label{" + key + "}", 1)[1]
        require(
            re.search(
                r"\\end\{lemma\}\s*\\begin\{proof\}", after.split(r"\end{proof}", 1)[0]
            )
            is not None,
            f"Missing proof after {key}",
        )
    abstract = (
        main.split(r"\abstract{")[1].split(r"\keywords{")[0].strip().removesuffix("}")
    )
    words = len(re.sub(r"\$[^$]+\$", "formula", abstract).split())
    require(
        words
        and "\n\n" not in abstract
        and not re.search(r"\\(?:cite|[cC]ref)", abstract),
        "Abstract must stand alone in one paragraph",
    )
    disclosure = read_document("disclosure.tex").strip()
    require(
        disclosure
        and disclosure in main.split(r"\section*{Acknowledgements}")[1]
        and disclosure in read_document("cover-letter.tex"),
        "Check AI disclosure in manuscript and cover letter",
    )
    for doc, body in docs.items():
        figures = re.findall(r"\\begin\{figure\}(.*?)\\end\{figure\}", body, re.DOTALL)
        require(
            len(figures) == 1
            and all(
                re.search(
                    r"\\caption\{.*?\}\s*\\label\{[^}]+\}\s*\\figurealt\{[^}]+",
                    figure,
                    re.DOTALL,
                )
                for figure in figures
            ),
            f"Missing figure description: {doc}",
        )
        require(
            r"\bibliographystyle{imajna}" in body, f"Wrong bibliography style: {doc}"
        )
    lean = set(
        re.findall(
            r"[\x60]([\w.]+)[\x60]",
            source.split("*Scope of the accompanying Lean formalization.*")[1].split(
                "#set heading"
            )[0],
        )
    )
    require(
        lean and lean <= set(re.findall(r"\\leanid\{([^}]+)\}", docs["supplement"])),
        "Lean identifier coverage has changed",
    )
    for figure in ("energy.png", "grading.png"):
        require(
            (ROOT / "figures" / figure).read_bytes()
            == (ROOT.parent / "GradedCNSAV/results" / figure).read_bytes(),
            f"Figure differs: {figure}",
        )
    bib = (ROOT / "references.bib").read_text(encoding="utf-8")
    records = dict(re.findall(r"^@\w+\{(\w+),(.*?)^\}", bib, re.MULTILINE | re.DOTALL))
    yaml = source.split("\x60\x60\x60yaml\n", 1)[1].split("\x60\x60\x60", 1)[0]
    entries = dict(re.findall(r"^(\w+):\n((?:^[ \t].*\n)+)", yaml, re.MULTILINE))
    require(
        records.keys() == entries.keys() | {"GradedCNSAVData"} and len(entries) == 56,
        "BibTeX key mismatch",
    )
    dois = 0
    for key, entry in entries.items():
        expected = re.findall(r'^    doi: "([^"]+)"', entry, re.MULTILINE)
        require(
            re.findall(r"doi = \{([^}]+)\}", records[key]) == expected,
            f"DOI mismatch: {key}",
        )
        dois += len(expected)
    require(dois == 55, "Expected 55 DOIs")
    print(
        f"{len(original)} original labels, {len(labels)} total, {len(lean)} Lean names, {words} abstract words, {len(records)} records, {dois} DOIs"
    )
    return set(records)


def output(*command: str | Path) -> str:
    """Read standard output, failing if a PDF utility returns an error."""
    return subprocess.check_output(command, text=True, encoding="utf-8")


def check_repository_links(pdf: Path, home: str) -> None:
    """Check the clickable project URLs, including the main dataset citation."""
    urls = [
        line.split()[-1]
        for line in output("pdfinfo", "-url", pdf).splitlines()
        if home in line
    ]
    expected = 2 if pdf.stem == "main" else 1
    require(
        len(urls) >= expected and set(urls) == {home},
        f"{pdf}: expected repository links to {home}, found {urls}",
    )


def check_edition(
    directory: Path, docs: dict[str, str], records: set[str], home: str
) -> None:
    """Check last-pass logs, printed references and actual remote PDF destinations."""
    links = {}
    for doc, body in docs.items():
        stem = directory / doc
        pdf = stem.with_suffix(".pdf")
        check_repository_links(pdf, home)
        if directory == BUILD:
            require(
                pdf.read_bytes() == (ROOT / pdf.name).read_bytes(),
                f"Review PDF differs: {pdf.name}",
            )
        log = stem.with_suffix(".log").read_text(errors="replace")
        biblog = stem.with_suffix(".blg").read_text(errors="replace")
        for line in (log + "\n" + biblog).splitlines():
            require(
                not re.search(
                    r"^!|Warning|[Ee]rror:|LaTeX Error|Missing character|Overfull|undefined references|undefined citations|There (?:was|were) \d+ error message",
                    line,
                ),
                f"{stem}: {line}",
            )
        text = output("pdftotext", "-layout", pdf, "-")
        require("??" not in text, f"Unresolved references: {stem}")
        for command, slanted, straight in (("le", "⩽", "≤"), ("ge", "⩾", "≥")):
            expected = len(
                re.findall(r"\\" + command + r"(?:q(?:slant)?)?(?![A-Za-z])", body)
            )
            require(
                text.count(slanted) == expected and straight not in text,
                f"{stem}: expected {expected} instances of {slanted}, got {text.count(slanted)}",
            )
        require(
            ("lineno.sty" in log) == (directory == BUILD),
            f"Incorrect review option: {stem}",
        )
        aux = stem.with_suffix(".aux").read_text()
        labels = dict(
            re.findall(
                r"^\\newlabel\{([\w-]+)\}\{\{.*\}\{([\w.:-]+)\}\{\}\}$",
                aux,
                re.MULTILINE,
            )
        )
        require(
            labels.keys() == set(re.findall(r"\\label\{([\w-]+)\}", body)),
            f"Label mismatch: {stem}",
        )
        destinations = set(
            re.findall(r'\]\s+"([^"]+)"', output("pdfinfo", "-dests", pdf))
        )
        require(
            set(labels.values()) <= destinations,
            f"Missing named destinations: {set(labels.values()) - destinations}",
        )
        links[doc] = labels
        for key, anchor in labels.items():
            expected_type = key.partition("-")[0]
            expected_type = {
                "lem": "lemma",
                "prop": "proposition",
                "thm": "theorem",
            }.get(expected_type)
            if expected_type:
                require(
                    anchor.startswith(expected_type + ".")
                    and rf"\newlabel{{{key}@cref}}{{{{[{expected_type}]" in aux,
                    f"Incorrect statement reference type: {key}",
                )
        citations = {
            k.strip()
            for group in re.findall(r"\\cite[pt](?:\[[^]]*\]){0,2}\{([^}]+)\}", body)
            for k in group.split(",")
        }
        bbl = stem.with_suffix(".bbl").read_text()
        bibitems = re.findall(r"\\bibitem\[[^\]]+\]\{(\w+)\}", bbl.replace("\n  ", " "))
        cited_years = dict(re.findall(r"\\bibcite\{([\w-]+)\}\{\{\d+\}\{(\d{4})", aux))
        targets = {
            d.removeprefix("cite.") for d in destinations if d.startswith("cite.")
        }
        require(
            citations == set(bibitems) == cited_years.keys() == targets
            and citations <= records,
            f"Author-year citation mismatch in {stem}: {citations ^ set(bibitems)}, {citations ^ cited_years.keys()}, {citations ^ targets}",
        )
        require(
            "ima-authoring-template.cls" in log
            and "IMA Journal of Numerical Analysis" in text,
            f"Incorrect template: {stem}",
        )
        require("Alt text:" in text, f"Figure description missing: {stem}")
        require(
            text.count("□") == body.count(r"\begin{proof}"),
            f"Missing proof marker: {stem}",
        )
        references = re.split(r"\bR\s*EFERENCES\b", text)[-1]
        require(
            references != text
            and len(re.findall(r"\((?:19|20)\d\d[a-z]?\)", references))
            >= len(citations),
            f"Check author-year references in {stem}",
        )
        if doc == "main":
            require(
                "[dataset]" in references and "GradedCNSAVData" in citations,
                "Missing dataset entry",
            )
        if doc == "supplement":
            require(
                len(pdf.read_bytes()) <= 1_500_000,
                "Supplement exceeds IMAJNA file size",
            )
        print(
            f"{pdf.relative_to(ROOT)}: {text.count(chr(12))} pages, {len(bibitems)} citations, {log.count('Underfull')} underfull boxes, no errors/warnings/overfull boxes"
        )
    for doc, other in (DOCS, DOCS[::-1]):
        targets = {
            links[other][k] for k in referenced_labels(docs[doc]) if k in links[other]
        }
        rows = output(
            "texlua", ROOT / "scripts/pdf_links.lua", directory / (doc + ".pdf")
        ).splitlines()
        actions = [row.split("\t") for row in rows]
        require(
            all(file == other + ".pdf" for _, file, _ in actions),
            f"Wrong external file: {doc}",
        )
        actual = {destination for _, _, destination in actions}
        require(
            targets and targets == actual,
            f"{doc}: unexpected/missing external targets {actual ^ targets}",
        )
        print(
            f"{doc} -> {other}: {len(actions)} link annotations, {len(targets)} distinct targets verified"
        )


def main() -> None:
    """Audit the outputs of the review and nonreview Just recipes."""
    docs = {name: read_document(name + ".tex") for name in DOCS}
    keys = check_sources(docs)
    letter = ROOT / "cover-letter.pdf"
    require(
        letter.read_bytes() == (BUILD / "cover-letter.pdf").read_bytes()
        and "Disclosure of AI use" in output("pdftotext", letter, "-"),
        "Missing cover-letter disclosure",
    )
    require(
        not re.search(
            r"^!|Warning|Overfull|Missing character",
            (BUILD / "cover-letter.log").read_text(errors="replace"),
            re.MULTILINE,
        ),
        "Check cover-letter log",
    )
    metadata = (ROOT / "metadata.tex").read_text(encoding="utf-8")
    home = re.search(
        r"^\\newcommand\{\\ProjectHome\}\{([^{}]+)\}", metadata, re.MULTILINE
    )
    if not home or not re.fullmatch(r"https://github\.com/[\w.-]+/[\w.-]+", home[1]):
        raise SystemExit("Expected the GitHub repository root in metadata.tex")
    check_repository_links(letter, home[1])
    for directory in (BUILD, BUILD / "nonreview"):
        check_edition(directory, docs, keys, home[1])


if __name__ == "__main__":
    main()
