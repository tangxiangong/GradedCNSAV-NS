# IMA Journal of Numerical Analysis submission

The paper uses Oxford University Press's [IMA template](https://academic.oup.com/imajna/pages/General_Instructions) with the `imanum`, `namedate` and `webpdf` options. The unmodified class identifies itself as v1.0 (18 December 2021). The [OUP distribution](https://static.primary.prod.gcms.the-infra.com/static/site/imamat/document/ima-authoring-template.zip?node=ad2e6afe141e2df8c873) includes the licence and examples. The shared preamble replaces the production DOI line with the manuscript type for submission.

## Files for the editorial system

| File | Designation | Contents |
| --- | --- | --- |
| [main.pdf](main.pdf) | Manuscript | Eleven numbered sections, proofs of all 16 statements in the article, three tables, one figure with alt text, acknowledgements, data availability and references |
| [supplement.pdf](supplement.pdf) | Supplementary numerical analysis | Peer-review supplement, S1–S6, including two additional results, the remaining 12 data tables, energy plot and verification details |
| [cover-letter.pdf](cover-letter.pdf) | Cover letter | Scope of the paper and the same AI disclosure as in the manuscript |

Use the separate PDF files for initial submission. Keep the filenames `main.pdf` and `supplement.pdf` together for local cross-document links. Each reference also prints its section, table, figure or equation number. The [supplement guidelines](https://academic.oup.com/imajna/pages/Submitting_Supplementary_Material) require submission with the manuscript.

## Before submission

1. Enter the author's name, full postal address, affiliation and corresponding email in [metadata.tex](metadata.tex). Check the short author name for the running head.
2. Replace the author field of `GradedCNSAVData` in [references.bib](references.bib) with the dataset creator's bibliographic name in `Surname, Given names` order. This lets BibTeX sort the reference and select the correct surname. The data and code links point to the public repository. Use the archival identifier if one is assigned.
3. Confirm the model names, use of AI, independent verification and responsibility statement in [disclosure.tex](disclosure.tex). This file is included in both the acknowledgements and [cover letter](cover-letter.tex). Check funding and any thesis or preprint disclosures applicable to the submission.
4. Rebuild and inspect the three PDFs. No publication DOI, volume, acceptance date or journal decision is assumed.

## Rebuild

Run `just` here with a current TeX Live installation. It runs pdfLaTeX and BibTeX for both documents, resolves the external references in both directions and compiles the cover letter. No network access, data regeneration, Julia or Lean build is needed. The source-only build uses the files here and in `sections/`, `supplements/`, `tables/` and `figures/`.

| Recipe | Result |
| --- | --- |
| `just` | Submission PDFs with continuous manuscript line numbers |
| `just nonreview` | Copies of the article and supplement without line numbers in `.build/nonreview/` |
| `just tables` | Regenerate static numerical tables from the adjacent `GradedCNSAV/results/` archive |
| `just figures` | Copy the archived grading and energy plots into `figures/` for standalone builds |
| `just check` | Build both layouts and check the bibliography, links, proof placement, figures and numerical tables |

The audit uses Python 3.10+, Poppler (`pdfinfo`, `pdftotext`) and TeX Live's `texlua`. The 13 original tables are checked against the CSV data and the 50-page Typst edition. The four-row summary uses four decimal places for observed orders, with a separate check at the three places displayed by the original table.

[shared.tex](shared.tex) contains mathematical notation, theorem numbering, cross-references, line numbering and the figure alt-text command. [imajna.bst](imajna.bst) is a local adaptation of the template's recommended `abbrvnat` style. It implements surname-first author–year entries, article numbers, DOI links and a dataset citation with the repository URL. The complete database retains the original 56 literature records in addition to the dataset.
