# Iterated complex ratios at positive steady states

[Ahmad Mokhtar, Haripriya Sridharan and Robyn P. Araujo, *Matroids reveal structural
sources of robustness via sparse invariants in general chemical reaction networks*](https://doi.org/10.64898/2026.12.17.774977)
(bioRxiv, version posted 18 December 2026) motivates this development. Proposition
4.12 supplies the free-coordinate idea. Remark 3.5 and §5.1 show how mass-action
substitution can reveal additional equations. The iteration below generalizes that
step. Completeness below requires explicit hypotheses. No priority claim is made.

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

## Run without a known positive steady state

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

The [calculator](../scripts/ratio_closure.py) reads a JSON file or stdin.
Supply `numSpecies` and a `reactions` array. Each entry has full-length
nonnegative integer arrays `source` and `target` and a positive `rate`.
Use integers or rational strings for rates. Optional species names are
annotations. Indices are zero-based.

Each productive round reports the exponent rank, the proportionality classes of
reactant vectors on the restricted kernel (`series`), and cumulative species
and ratio values (`acr`, `crr`). Each ratio triple gives numerator index,
denominator index and value. The default run distinguishes three outcomes.

- **Feasible.** The calculator produces a witness by setting free log coordinates
  to zero and solving for the pivots. If rows remain, it checks a rational
  candidate against the original field. If the merged matrix vanishes,
  consistency suffices. Positive roots are exact, so
  `{"positiveRoot": 2, "radicand": "2"}` denotes √2.
- **Infeasible.** An activity is forced to zero, two activities have opposite
  signs, a balance row is one-signed, or the inferred ratios are inconsistent.
  No robustness values are returned.
- **Unknown.** Failure of a candidate does not exclude other solutions. An
  irrational intermediate column weight also stops the rational matrix engine.
  Any `conditionalRounds` are implications for positive solutions if they exist.

For compatibility a positive rational `reference` may be supplied. The program
checks stationarity exactly, scales columns by the reference monomials and
keeps the original three-field output. The two unit-rate fixtures now contain
only the reactions, rates and species metadata.

## What completeness means

Write the steady-state equations as Aθ(x) = 0, with θᵢ(x) = xʸⁱ. The new
[affine closure](../CRNT/Design/AffineRatioClosure.lean) works on the original
kernel. An equation xᵈ = c is stored as (−log c, d) acting on (1, log x).

1. Start with the zero space of equations. If the current span implies
   θᵢ = c θⱼ, substitute and add c times column i to column j.
2. Compare coordinate functionals modulo the merged row space. If their
   remainders are proportional by a positive factor r, add the equation
   (−log r, yᵢ − yⱼ). Take the linear span and repeat. The Python implementation
   tracks logarithms by rational powers of positive numbers without rounding.
3. A pure nonzero constant equation signals inconsistency. Otherwise there is
   a positive solution of the **inferred equations**. When the merged matrix
   vanishes, every such solution is a steady state.

The following results are in `CRNT.RatioClosure.Affine`.

| Result | Scope |
|---|---|
| `sound`, `stabilized` | All positive solutions obey the equations. At most one dimension beyond the species count is needed to represent inconsistency. |
| `stage_eq_map`, `projected_iff` | With any positive steady state, each round equals the corresponding [normalized round](../CRNT/Design/RatioClosure.lean) lifted through that point. The choice of reference cannot change the exponent span. |
| `consistent_iff`, `feasible_iff` | Absence of the constant contradiction is equivalent to positive feasibility of the affine slice, and of the full system when residual rank is zero. |
| `complete`, `ratio_iff`, `acr_iff` | For consistent zero-residual systems, span membership captures **all** real affine log invariants, including every fixed ratio between arbitrary monomials and every ACR coordinate. |
| `complete_iff`, `complete_of_witnesses` | Even with residual equations, completeness for real affine log invariants holds exactly when the homogeneous log points of positive solutions span the orthogonal complement of the inferred equations. A spanning family of witnesses suffices. This criterion can require additional mathematical work. |

`toricCertified` tests for zero residual. The conclusion concerns positive
solutions. It does not establish binomial generation of a polynomial ideal.

### Why a nonzero residual needs another test

The [Lean counterexample](../CRNT/Examples/RatioIncompleteness.lean) has unit
rates and reactions ∅ → 2X, X → ∅ and 2X → X. The field factors as
2 − x − x² = (1 − x)(2 + x). There is exactly one positive steady state, x = 1,
so the positive locus is toric and X is robust. Yet the linear kernel contains
both (1,1,1) and (2,1,3). The first forces any proportionality constant to one,
and the second separates every pair. Both closures stay at zero at every depth.
The [fixture](../test/ratio_closure/stalled.json) reproduces this failure.

## Closing the gap with a positive factor

For a vector field F, a charge q and positive c, suppose

    q · F(x) = P(x) (xᵃ − c xᵇ)

with P strictly positive on the positive orthant. At steady state we can cancel
P and insert the affine log equation for a − b. Neither complex has to occur
in the source list. [PositiveFactor](../CRNT/Design/PositiveFactor.lean)
proves cancellation against the original field in `cancel_balance`.
`Valid.factor` permits identities derived using earlier equations.
`Valid.advance` allows another ordinary round. `Valid.complete` proves
completeness for all affine log invariants when the resulting space is
consistent and its weighted equalities imply all balances.

For the stalled example, take q = −1 and P = x + 2. The new equation fixes
x = 1. [`seeded_complete`](../CRNT/Examples/RatioIncompleteness.lean)
proves that this single addition recovers the entire affine invariant space.
In the [two-species fixture](../test/ratio_closure/combined.json), the balances
are F₁ = 1 − xy − 2xy² and F₂ = F₁ + 2 − y − y². Their difference gives
(F₁ − F₂)/2 = (1 + y/2)(y − 1). This fixes y = 1, so merging xy and xy²
in F₁ fixes x = 1/3. Neither example requires a supplied reference.

```sh
python3 scripts/ratio_closure.py --factors test/ratio_closure/stalled.json
python3 scripts/ratio_closure.py --factors test/ratio_closure/combined.json
python3 scripts/ratio_closure.py --lean-factors test/ratio_closure/combined.json > /tmp/Combined.lean
lake env lean /tmp/Combined.lean
```

The opt-in [search](../scripts/positive_factors.py) tries original and echelon
balance rows with at least three terms. It tests source differences and their
primitive directions. Along each direction it groups exponents into chains
and divides each chain polynomial by t − c. A positive cofactor forces a
single sign change as t passes c. Exact bisection and the rational root
denominator bound give a candidate from the first chain. Every chain must
divide exactly with nonnegative quotient coefficients after orienting the
row. The JSON includes the signed charge and the nonzero cofactor terms.
The CLI seeds once, then runs ordinary closure. It skips chains spanning
more than 128 steps, and can miss other charges, directions, irrational
constants and positive cofactors with mixed coefficients. An empty search
does not establish absence of invariants.

`--lean-factors` emits a network, rate vector and conditional proofs for the
factor seeds. It adds a separate existence proof when the CLI finds a rational
witness. Check the generated network against the input and compile the file.
Lean verifies the emitted statements, leaving the translation from JSON,
search coverage and downstream CLI rounds outside that check. For unresolved
feasibility the seeds remain conditional.

## Independent polynomial decisions

The optional `--decide` mode bypasses pairwise closure. It checks positive
feasibility first. For a ratio xᵃ/xᵇ it then asks for two positive steady states
x and z at the same rates with xᵃ zᵇ ≠ zᵃ xᵇ. Lean proves the equivalence in
`pinned_iff_no_counterexample`. The implementation uses Z3 for the polynomial
queries. Lean does not verify the solver's answers or the Python arithmetic.

```sh
python3 -m venv .lake/ratio-solver
.lake/ratio-solver/bin/python -m pip install -r scripts/ratio_solver_requirements.txt
.lake/ratio-solver/bin/python scripts/ratio_closure.py --decide test/ratio_closure/stalled.json
.lake/ratio-solver/bin/python -m unittest discover -s test -p 'ratio_closure_cli.py' -v
```

The solver checks every species and every unordered pair. To check additional
monomial ratios, add a top-level `queries` array. For example,
`[{"numerator":[2,1],"denominator":[0,1]}]` asks whether A²B/B is fixed.
The solver returns fixed values, pairs of counterexamples under `varying`,
or unresolved queries under `unknown`. Algebraic values use the exact Z3
root expression. `complete` means every requested query was decided. The
default timeout is 10,000 ms **per check**, adjustable via `--timeout-ms`.
This mode can be expensive and does not enumerate all possible exponent
vectors. No total concentrations or compatibility class constraints are imposed.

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

The trajectory and edit results remain conditional. A fixed concentration at
steady state alone establishes neither convergence nor the minimal reaction
changes that would remove robustness.
