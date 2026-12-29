// The chapter files import these helpers. Layout is configured by the entry point.
#let solL = $dot(L)^2(Omega)$
#let solV = $dot(H)_0^1(Omega)$
#let ltwo(v) = $norm(#v)_(L^2(Omega))$
#let lp(v, q) = $norm(#v)_(L^(#q)(Omega))$
#let hnorm(v, r) = $norm(#v)_(H^(#r)(Omega))$
#let dnorm(v, r) = $norm(#v)_(H_h^(#r)(Omega))$
#let statement(name, title: none, body) = figure(
  body,
  kind: "statement",
  supplement: name,
  caption: title,
  numbering: "1",
  placement: none,
)
#let theorem = statement.with([Theorem])
#let lemma = statement.with([Lemma])
#let proposition = statement.with([Proposition])
#let proof(body) = block(breakable: true, above: 0.45em, below: 0.65em)[
  *Proof.* #body #h(0.5em)#h(1fr) $square$
]
#let unnum(body) = {
  set math.equation(numbering: none)
  body
}
#let data(name) = csv("../GradedCNSAV/results/" + name + ".csv", row-type: dictionary)
// Keep the printed precision in the tables identical to the LaTeX edition.
#let fixed(value, digits: 3) = {
  let parts = str(calc.round(float(value), digits: digits)).split(".")
  let fraction = parts.at(1, default: "")
  parts.first() + "." + fraction + "0" * (digits - fraction.len())
}
#let sci(value, digits: 3) = {
  let x = float(value)
  if x == 0 { return [0] }
  let e = int(calc.floor(calc.log(calc.abs(x))))
  let y = calc.round(x / calc.pow(10., e), digits: digits)
  if calc.abs(y) >= 10 {
    e += 1
    y /= 10
  }
  let mantissa = fixed(y, digits: digits)
  $#mantissa times 10^(#e)$
}
#let result-table(headers, rows, caption) = figure(
  {
    set text(size: 9pt)
    show math.equation: set text(size: 9pt)
    table(
      columns: headers.len(), align: right + horizon, inset: (x: 4pt, y: 4pt),
      stroke: none,
      table.hline(stroke: 0.65pt),
      table.header(..headers),
      table.hline(stroke: 0.35pt),
      ..rows.flatten(),
      table.hline(stroke: 0.65pt),
    )
  },
  caption: caption,
  kind: table,
  placement: none,
)
