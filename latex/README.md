# IMA Journal of Numerical Analysis manuscript

The [article](main.pdf) is built from [main.tex](main.tex), [sections](sections/), [tables](tables/) and [references.bib](references.bib). The article contains the mathematical arguments, seven tables and the scope of the formal proofs. The [cover letter](cover-letter.pdf) uses the same title and disclosure.

## Documents

The manuscript uses the OUP IMA class in `imanum` mode with author–year citations. The local bibliography style links DOIs. The byline and correspondence details are placeholders. Set the byline in [metadata.tex](metadata.tex) and review [disclosure.tex](disclosure.tex) before preparing a signed copy. The outputs are local drafts.

Run these commands in this directory with TeX Live, BibTeX, Typst with the eval command, Python 3.10 or newer, Poppler and just.

| Command | Output |
| --- | --- |
| `just` | `main.pdf` with line numbers and `cover-letter.pdf` |
| `just nonreview` | Reading copy under `.build/nonreview/main.pdf` |
| `just tables` | Rebuild all seven table bodies from the Julia archive |
| `just check` | Build and audit both LaTeX layouts, the archive and the printed entries of the Typst edition |

For a full reproduction following a data change, run from the repository root

```sh
typst compile --root . typst/nonsmooth_cn_sav.typ
just --justfile latex/Justfile tables check
```

[The table script](scripts/generate_tables.py) verifies grids, both prediction cutoffs, trial sets, reference differences, orders and critical-data diagnostics. It independently integrates the two bubble derivatives against all cubic monomials and checks the exact squared norm using rational arithmetic. [The document audit](scripts/verify_documents.py) checks label correspondence, the journal's section counters and the continuous Typst counters, citations, proof markers, actual PDF destinations and all printed table rows against the CSV files. It compares the six reported order ranges and the short-interval order in the prose with the full-precision data. It inspects the parsed Typst math, including inline formulas, to detect arguments accidentally absorbed into scripts. Four pairs of erroneous and corrected expressions check subscript, integral limit, derivative and inner-product grouping. Both editions read the same bibliography. No supplementary document is required.
