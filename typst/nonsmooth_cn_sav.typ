// Compile from the repository root with:
// typst compile --root . typst/nonsmooth_cn_sav.typ
#import "shared.typ": unnum

#let paper-title = [Second-Order Error Estimates for a Weighted Crank–Nicolson SAV Finite Element Method for the Navier–Stokes Equations with Critical Initial Data]
#let authors = ()
#let affiliations = ()
#set document(title: paper-title.text, author: authors)
#set page(
  paper: "a4",
  margin: (top: 23mm, bottom: 23mm, left: 24mm, right: 24mm),
  numbering: "1",
  number-align: center,
  header: context {
    if counter(page).get().first() > 1 {
      set text(size: 8.5pt, fill: rgb("#555555"))
      [Weighted CN–SAV finite elements with critical initial data]
      line(length: 100%, stroke: 0.35pt + rgb("#aaaaaa"))
    }
  },
)
// #set text(font: ("Libertinus Serif", "Noto Serif CJK SC"), size: 11pt, lang: "en")
#set par(justify: true, leading: 0.52em, spacing: 0.7em)
#set heading(numbering: "1.")
#show heading.where(level: 1): set text(size: 13.5pt)
#show heading.where(level: 2): set text(size: 11.5pt)
#set math.equation(numbering: "(1)", supplement: [Eq.])
#show math.equation: set block(above: 0.75em, below: 0.75em)
#set figure(gap: 0.65em)
#show figure.where(kind: "statement"): it => align(left)[#block(
  breakable: true,
  above: 0.8em,
  below: 0.8em,
)[
  #strong[#it.supplement #context counter(figure.where(kind: "statement")).display(it.numbering)#if it.caption != none { [ (#it.caption.body)] }.] #it.body
]]

#align(center)[
  #set par(justify: false)
  #text(size: 18pt, weight: "bold", hyphenate: false, paper-title)
  #if authors.len() > 0 {
    v(0.8em)
    authors.join(", ")
  }
  #if affiliations.len() > 0 {
    v(0.35em)
    text(size: 10pt, affiliations.join("; "))
  }
]
#v(0.8em)
#block(inset: (left: 8mm, right: 8mm))[
  #align(center)[*Abstract*]
  We study the numerical solution of the two-dimensional
  Navier–Stokes equations with initial value in $dot(L)^2(Omega)$,
  where $Omega$ is a convex polygon. The solution need not be smooth at the
  initial time. We discretize the equations in space by the Taylor–Hood
  or Stokes–MINI finite element method and in time by a weighted
  Crank–Nicolson scalar auxiliary variable (SAV) method on a graded
  temporal mesh. A linear Oseen predictor is used on an initial interval.
  Subsequently both velocities in the convection term are extrapolated.
  The convecting velocity is projected onto a divergence-free
  Raviart–Thomas space. We discretize the equation for a prescribed
  exponential SAV together with the momentum equation. Their coupling
  yields an unconditional joint energy estimate. Apart from the
  Raviart–Thomas projection, each time step requires two linear solves.
  After the initial interval the two solves share a Stokes matrix.
  We first establish regularity estimates for the numerical solution
  and then estimate the error in a negative norm and in the $L^2$ norm.
  We obtain second-order convergence in time and nearly second-order
  convergence in space at positive time levels without any restriction
  on the ratio of the temporal and spatial mesh sizes. We also prove
  second-order temporal error estimates for the velocity gradients at the nodes and midpoints of positive time
  intervals.
  Numerical results are presented for both finite element methods.
]
#v(0.3em)
*Keywords:* Navier–Stokes equations, nonsmooth initial value, finite element
  method, graded temporal mesh, Crank–Nicolson method, error estimates.

#include "introduction.typ"
#include "semidiscretization.typ"
#include "interpolation.typ"
#include "space.typ"
#include "semidiscrete.typ"
#include "spatial-rate.typ"
#include "method.typ"
#include "error-equation.typ"
#include "linear.typ"
#include "convergence.typ"
#include "error.typ"
#include "experiments.typ"

#heading(numbering: none)[Acknowledgements]
_Use of artificial intelligence._ The author proposed the original extrapolated CN–SAV scheme and developed the main ideas of the earlier analysis. OpenAI Codex assisted with the design and analysis of the time discretization, the mathematical proofs, the Julia implementation, the numerical studies, the Lean 4 formalization and the preparation of the manuscript. Gemini 4 Neon was used for English-language editing of an earlier version.

#heading(numbering: none)[Data and code availability]
The accompanying files include the Julia implementation, numerical tables and Lean 4 proofs. The project repository is #link("https://github.com/tangxiangong/GradedCNSAV-NS"). @w-sec-numerics describes the numerical checks and the scope of the formalization.

#let bibliography-data = read("../latex/references.bib").replace("$\\theta$", "θ")
#bibliography(bytes(bibliography-data), style: "springer-mathphys")
