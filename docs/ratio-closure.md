# Iterated complex ratios at positive steady states

[Ahmad Mokhtar, Haripriya Sridharan and Robyn P. Araujo, *Matroids reveal structural
sources of robustness via sparse invariants in general chemical reaction networks*](https://doi.org/10.64898/2026.12.17.774977)
(bioRxiv, version posted 18 December 2026) motivates this development. Proposition
4.12 supplies the free-coordinate idea. Remark 3.5 and §5.1 show how mass-action
substitution can reveal additional equations. The iteration below generalizes that
step. No priority or completeness claim is made.

## What the second round buys

In the [Figure 4 network](../CRNT/Examples/RatioClosure.lean), the first round fixes
the ratio of XT to XD. Hence XT·Yp and XD·Yp have the same ratio. Substituting it
into the remaining three-term balance pins Yp. Lean checks the balances against
all 14 reactions. In the namespace `CRNT.Examples.RatioClosure.EnvZ`,

- `exists_positive` constructs a positive steady state for **every** positive rate
  vector by choosing X = Y = 1. It does not specify conserved totals.
- `yp_not_first` proves that the Yp coordinate direction is absent from the first
  exponent span for the nine reactant columns. `yp_gap` puts it in the second.
- `robust` proves fixed-rate ACR for Yp (index 5), concentration ratio robustness
  for XD/XT, and positive-locus toricity. `standard` discharges the existence
  hypothesis. The value may vary with the rates.

For Remark 3.5, the balances give A = k₁/k₂ and B = k₁/(k₃ + k₄ A). The proof
uses the identity (A+B) − B = A − 0 between exponent vectors. The network
`Remark35.N` has positive steady states for all positive rates, and
`Remark35.standard` covers both species.

## Reproduce the calculation

From the repository root, using Lean and Python 3.11+ with the standard library,

```sh
lake build test.RatioClosureAudit
python3 scripts/ratio_closure.py test/ratio_closure/envz.json
python3 scripts/ratio_closure.py test/ratio_closure/remark35.json
python3 -m unittest discover -s test -p 'ratio_closure_cli.py' -v
```

| Unit-rate fixture | First round | Second round | Residual rank |
|---|---|---|---|
| [EnvZ–OmpR](../test/ratio_closure/envz.json) | rank 6, classes of sizes 5, 2, 2, XD/XT = 2 | rank 7, Yp = 2/3 | 0 |
| [Remark 3.5](../test/ratio_closure/remark35.json) | rank 1, A = 1 | rank 2, B = 1/2 | 0 |

The [discovery script](../scripts/ratio_closure.py) accepts a JSON file or stdin.
Supply `numSpecies`, a positive `reference` vector, and a `reactions` array.
Each entry has full-length nonnegative integer arrays `source` and `target`
and a positive `rate`. Use integers or rational strings for rates and reference
concentrations. Optional species names are annotations. All indices are zero-based.
The script rejects a nonstationary reference using exact arithmetic.

Each productive round reports the exponent rank, groups of reactant vectors with
equal normalized activities on the restricted kernel (`series`), and cumulative
species and ratio values (`acr`, `crr`). Each ratio triple gives numerator index,
denominator index and value. A zero residual rank means the merged matrix vanishes,
so the inferred binomials suffice. A nonzero residual rank leaves toricity undecided.
The calculator is an independent implementation for rational inputs. Its JSON
output has no Lean verification status. The Lean examples prove their results
directly at arbitrary positive real rates.

## Why closure is sound

Write the field as Aθ(x) with θᵢ(x) = xʸⁱ. Fix rates and a positive steady state
x₀. Normalize vᵢ = θᵢ(x)/θᵢ(x₀) and use the kernel K of A diag(θ(x₀)).
This scaling matters when merging columns with unequal reference activities.
The [Lean development](../CRNT/Design/RatioClosure.lean) uses the following rules.

1. Start with W = {0} in species exponent space. Require vᵢ = vⱼ whenever
   yᵢ − yⱼ belongs to W. In a matrix calculation this sums the **scaled**
   columns in each class.
2. For every pair equal on all of K subject to those equalities, add yᵢ − yⱼ
   to W and take the linear span. The script compares coordinate functionals
   modulo the merged row space, avoiding enumeration of circuits.
3. Repeat to a fixed point. On the positive orthant each new difference is
   orthogonal to log x − log x₀. This justifies the real span, including
   division by nonzero integer multiples. Rational row reduction suffices for
   rational data. No analogous inference on the boundary is assumed.

`sound` proves the orthogonality invariant. `stabilized` gives the species-count
bound on productive rounds, and `least` proves minimality among closed spaces.
`free_pair` permits overlap elsewhere in a spanning family. `canonical` supplies
the full network presentation using the existing mass-action factorization.
`Presents.acr` and `Presents.crr` read off unit vectors and differences of unit
vectors. `Presents.toric` requires a **reverse** implication, that every vector
respecting the inferred equalities satisfies the equations. The conclusion
`HasToricSteadyStates` concerns positive solutions. It does not establish
binomial generation of a polynomial ideal.

## Structural and dynamical scope

[ComplexCorank](../CRNT/Design/ComplexCorank.lean) works with all complexes and
fixed rates. If t counts terminal strong linkage classes and ℓ counts linkage
classes, the nullity of Y Aκ is t + dim(ker Y ∩ im Aκ), between max(t, ℓ + δ)
and t + δ. The paper's reactant-only convention removes p product-only zero
columns, subtracting p from nullity. When self-reactions are allowed, a singleton
terminal class need not be product-only. The full formula avoids identifying
these counts.

[ActivityRows](../CRNT/Design/ActivityRows.lean) gives additional checks.

| Question | Verified scope |
|---|---|
| Does the sign pattern exclude a solution? | A nonzero one-signed row rules out a positive activity vector. A positive kernel vector alone need not be realizable by monomials. The [audit](../test/RatioClosureAudit.lean) checks the example 1 − x + x². |
| Is there an integral coordinate? | `exists_row_iff` realizes a linear invariant of the original kernel by a species charge q. `Row.integrator` differentiates qᵀx along a trajectory. A relation obtained only after steady-state merging cannot automatically be used off equilibrium. |
| Does the output converge? | `Row.output_bound` gives exponential squared-error decay when the output equals the charge plus a constant and the effective gain has a positive lower bound. Other modes, bifurcations and stochastic behavior remain open. |
| What changes under an edit? | `Row.edit_iff` and `Row.edit_row` track the same charge after one column changes. `Row.minimal_columns` gives the minimum changed support for a prescribed row at a fixed nonzero charge with unrestricted real column edits. Realizability by a reaction catalogue and loss of every possible certificate are separate questions. |
| Can a rate depend on additional regulators? | `regulated_pin` augments exponents with labels for arbitrary positive state functions. Only a pure species direction certifies ACR. `Row.regulated_ratio` handles a shared multiplier directly. |

These are sufficient tests. Failure to infer a direction gives no general
counterexample to robustness. The development does not decide positive
feasibility, stability or optimal reaction edits for arbitrary networks.
