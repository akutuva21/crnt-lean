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

## General completeness for a specified monomial ratio

The results below apply to arbitrary finite mass-action networks with fixed
positive rates. Fix two complexes a and b, even if neither occurs in the
network. For two concentrations x and z write

    D(x,z) = xᵃ zᵇ − zᵃ xᵇ.

The ratio is fixed on a nonempty positive steady-state set exactly when that
set is nonempty and D vanishes on every pair of its points. This avoids
guessing the constant, which may be irrational. The following results use
the namespace `CRNT.RatioClosure.RealCertificate`.

| Result | What Lean proves | Limitation |
|---|---|---|
| [`reference_free`](../CRNT/Design/RatioGrid.lean) | An unconditional equivalence expressed entirely with grids and polynomial bounds | Infinitely many radii and unbounded resolution |
| [Finite completeness for specific classes](#finite-completeness-in-lean) | One species, algebraic systems, polynomial graphs and the squares example | Existence of identities gives no search bound |
| [`ratio_certificate_complete_unconditional`](../CRNT/Design/RealNullstellensatzComplete.lean) | **Unconditional** equivalence between positive feasibility + fixed ratio and (no infeasibility certificate ∧ finite polynomial ratio certificate) for every finite mass-action network | Existence of finite identities gives no effective degree bound; executable search uses a limited set of templates |
| [`certificate_iff`](../CRNT/Design/RealRatioCertificate.lean) | Parameterized reduction to two instances of the real Nullstellensatz (discharged unconditionally above) | — |
| [`weighted` and `of_cross`](../CRNT/Design/RealRatioCertificate.lean) | Concrete identities imply cross equality, and feasibility gives a fixed ratio | The executable search uses a limited set of templates |

These results concern each specified pair of natural exponent vectors. They
do not enumerate the full space of real affine log invariants. The earlier
zero-residual theorem covers that larger space under its own hypotheses.

### Why the reduction is exact

For each concentration coordinate introduce an auxiliary variable u and the
equation xᵢuᵢ² = 1. Every real solution has xᵢ > 0. Every positive xᵢ admits
uᵢ = 1/√xᵢ. The theorem `lift_iff` proves this equivalence, and `cross_iff`
uses the actual mass-action polynomials for both copies. Denote the lifted
equations by F = 0, and the polynomial to be tested by p. For the ratio test
use p = D. To exclude positive steady states use one copy and p = 1.

**Finite identities.** The [real Nullstellensatz](https://www.mi.uni-koeln.de/opt/wp-content/uploads/2015/06/laurent_vallentin_sdo_2012_05.pdf#page=222)
gives the mathematical converse to the following certificate check. Exhibit
a natural m and polynomials gⱼ and qᵢ satisfying

    p^(2m) + Σⱼ gⱼ² = Σᵢ qᵢ Fᵢ.

At a common zero of F the right side vanishes, so p vanishes. Lean proves
`Certificate.sound` directly. The external theorem enters `complete`,
`infeasible_complete` and `certificate_iff` as an explicit premise.
No new Lean axiom is declared. In particular a failed search for an identity
with p = 1 cannot certify feasibility.

**Unconditional grid criterion.** Introduce one more variable t and form

    V = (t p − 1)² + Σᵢ Fᵢ².

A real zero of V is exactly a counterexample to the implication F = 0 ⇒ p = 0,
together with t = 1/p. On the cube of sup norm at most n, `Bound` certifies
both a value bound and a Lipschitz bound A for V. It uses absolute values of
constants, adds bounds for sums and multiplies the bound by n + 1 for each
multiplication by a variable. For positive integer k test every grid point
with coordinates −n + j/k, 0 ≤ j ≤ 2nk. Require |V| > A/k at each point.
Rounding down moves any point by at most 1/k, so this check excludes zeros.
Conversely, on a zero-free cube |V| has a strictly positive minimum and some
finite k suffices. Lean proves both implications in `grid_iff`.

Thus the two-copy check must succeed at every radius. For existence, some
single-copy cube must have **no** successful grid check at any resolution.
This is stronger than a failed check at one k. The theorem gives no finite
global stopping rule. The grid argument is independent of the real
Nullstellensatz and is not the algorithm used by the CLI.

### Finite completeness in Lean

A certificate is a finite polynomial identity. The following results use
no real Nullstellensatz assumption. They establish existence of identities,
without an effective bound on the exponent, degrees, or number of squares.
They also leave the solver's template search separate from the existence proof.

| Lean result | Scope |
|---|---|
| [`univariate`](../CRNT/Design/RealTransfer.lean) | Real Nullstellensatz for one variable and any finite family, including the all-zero family |
| [`algebraic_nullstellensatz`](../CRNT/Design/RealSpecialization.lean) | Every coordinate is integral over ℝ in the quotient by the generated ideal. A finite-dimensional quotient suffices, including nonreduced quotients. |
| [`graph`](../CRNT/Design/RealHypersurface.lean) | Equations xᵢ = rᵢ(y) for arbitrary real polynomials and free parameters y. The more general `chart` allows a different polynomial parametrization for each field point. |
| [`one_species`](../CRNT/Design/RealTransfer.lean) | Every one-species network and every pair of complexes. The two-copy positivity lift uses four variables, so this needs more than the one-variable theorem. |
| [`finite_ratio` and `finite_exclusion`](../CRNT/Design/RealSpecialization.lean) | Every network satisfying the single-copy condition `PositiveAlgebraic` below |

For the network theorems, nonvacuous robustness is equivalent to the
conjunction of two statements. The two-copy cross polynomial has a certificate,
and the single-copy lifted system has **no** certificate for 1. The latter is
a negative condition. The equivalence alone does not turn a failed finite
search into a proof of feasibility. A positive solution or a separate
existence theorem still suffices for the constructive direction.

`PositiveAlgebraic` asks for integral coordinates only at solutions of the
balances with xᵢuᵢ² = 1 in domains over ℝ where a² + b² = 0 forces a = 0.
The two-square property is all that this part of the proof needs. It is
weaker than formal reality, which concerns arbitrary finite sums of squares.
The hypothesis quantifies over domain-valued solutions. Counting the real
solutions of the ODE alone does not discharge it.

In the [squares network](../CRNT/Examples/RealRatioSquares.lean) the first
balance polynomial is x((x − 1)² + (y − 1)²), and the second vanishes.
Every point (0,y) solves the polynomial equations. The positive lift makes
x invertible, so the two-square property forces x = y = 1. Lean verifies
the polynomial directly against the reactions, proves feasibility and
derives `every_ratio` for arbitrary complexes. This goes beyond the two
individual species queries replayed by the CLI.

### Unconditional real Nullstellensatz, Hilbert's 17th problem, and `BranchTransfer`

The general real Nullstellensatz is now **proved unconditionally in Lean** with zero `sorry`s and only standard Mathlib axioms (`[propext, Classical.choice, Quot.sound]`).

1. [`real_prime_iff`](../CRNT/Design/RealPrime.lean) proves that p has a
   certificate precisely when every real prime containing the equations
   contains p.
2. [`field_iff`](../CRNT/Design/RealTransfer.lean) passes to the fraction
   field of the separating quotient, proving `RealNullstellensatz U I ↔ Transfer U I`:
   certificates characterize validity over **all formally real field extensions** of ℝ.
3. [`exists_realClosed_extension`](../CRNT/Design/RealClosure.lean) proves the
   Artin–Schreier Real Closure Theorem via Zorn's lemma on `IntermediateField B (AlgebraicClosure B)`,
   embedding any formally real field `B ⊇ ℝ` into a real closed field `K ⊇ ℝ` with its unique
   strict linear order (`x ≤ y ↔ IsSquare (y - x)`).
4. [`exists_isRoot_of_sign_change`](../CRNT/Design/RealClosedIVT.lean) proves Laplace's
   algebraic Fundamental Theorem of Algebra (via `MvPolynomial.esymmAlgHom_surjective`),
   polynomial intermediate value theorem, polynomial Rolle's theorem, and mean-value monotonicity
   over every real closed field `K`.
5. [`exists_one_var_qe` and `exists_elim_fin`](../CRNT/Design/RealNullstellensatzComplete.lean)
   (building on [`CohenHormanderQE.lean`](../CRNT/Design/CohenHormanderQE.lean),
   [`CohenHormanderElim.lean`](../CRNT/Design/CohenHormanderElim.lean), and
   [`CohenHormanderMain.lean`](../CRNT/Design/CohenHormanderMain.lean)) implement the
   Cohen–Hörmander sign-table quantifier elimination algorithm with even-power pseudo-division,
   yielding uniform existential transfer between every real closed field `K ⊇ ℝ` and `ℝ`.
6. [`RealNullstellensatzComplete.lean`](../CRNT/Design/RealNullstellensatzComplete.lean)
   assembles the unconditional headline theorems:
   - `transfer_unconditional` (Artin–Lang homomorphism transfer for all finite `U, I`),
   - `realNullstellensatz_unconditional` (unrestricted finite real Nullstellensatz for all finite `U, I`),
   - `hilbert17_unconditional` (Hilbert's 17th problem for every type `V`, via [`Hilbert17.lean`](../CRNT/Design/Hilbert17.lean)),
   - `branchTransfer_unconditional` (`BranchTransfer U` for every finite `U`, via [`RationalSpecialization.lean`](../CRNT/Design/RationalSpecialization.lean)),
   - `ratio_certificate_complete_unconditional` (unconditional finite polynomial certificate
     completeness for positive monomial ratio robustness in every finite mass-action network).

### Search for independently checkable proofs

After installing the optional solver as above, run

```sh
lake build CRNT.Design.RealRatioCertificate
.lake/ratio-solver/bin/python scripts/ratio_closure.py --certify test/ratio_closure/squares.json
.lake/ratio-solver/bin/python scripts/ratio_closure.py --lean-certify test/ratio_closure/squares.json > /tmp/Squares.lean
lake env lean /tmp/Squares.lean
```

The [search](../scripts/ratio_certificates.py) avoids auxiliary variables.
It matches coefficients using exact linear constraints for

    P D^(2m) + R + q · (F(x), F(z)) = 0,

where F here is the original vector field. P has nonnegative coefficients
summing to one. R is a nonnegative combination of monomials times squares
of 1, variable differences, differences from 1, or expressions u + v − 2
for distinct variables. The multipliers q may have either sign. On positive
points P > 0 and R ≥ 0. Setting D = 1 and using one copy instead yields
a certificate of infeasibility. Python rechecks the coefficients as fractions.
The generated Lean proofs expand the original reaction sums and verify the
identity independently of Z3.

The [squares fixture](../test/ratio_closure/squares.json) has balances
x((x − 1)² + (y − 1)²) and zero. The old searches stall. With z = (u,v),
the first coordinate proof follows from

    2u F₁(x,y) + 2x F₁(u,v)
      = xu ((x − u)² + (x + u − 2)² + 2(y − 1)² + 2(v − 1)²).

The multiplier xu is strictly positive. The other coordinate follows by
exchanging the roles of the squared differences. Lean checks both and a
positive witness (1,1).

- The default queries are the individual species. A nonempty `queries`
  array replaces them with the specified ratios. `--degree` bounds monomial
  multipliers, including those on squares, from 0 through 8 (default 2).
  The search tries m = 1 and 2 with a 50,000-column limit. For the balance
  y − x, proving x/y fixed needs degree 3 in this template.
- `--certify` returns solver feasibility information and either
  `crossCertificates` or an `exclusionCertificate`. A missing identity or
  timeout is unresolved. Use `--decide` to look for counterexamples.
- `--lean-certify` emits `cross_i` for proved implications. A rational witness
  or a one-species sign bracket also gives `feasible` and nonvacuous
  `fixed_i` statements. For example 2 − x² changes sign between 1 and 2,
  so `bracket` uses the intermediate value theorem without a known root.
  Otherwise only the conditional equality is exported. An exclusion proof
  gives `infeasible` alone. Unresolved queries are marked in partial exports.
  If no identity is found the export fails.
- Compare the emitted network and query with the input. Lean checks the
  generated statements. The JSON translation, solver status, search limits
  and choice of identities remain outside the kernel.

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
