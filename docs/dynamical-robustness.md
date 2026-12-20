# From deterministic time averages to stationary robustness

To test regulation of an output y at a setpoint c, take h = y − c. A steady-state
identity only controls constant trajectories. A long-run claim must also handle
recurrent trajectories and mixtures of invariant laws. For example, a periodic
orbit contributes its average over one period.

## Choosing a theorem

| Available evidence | Result |
|---|---|
| A continuous forward semiflow on a compact metrizable K | [`Forward.uniform_iff` and `Forward.closure_iff`](../CRNT/Design/FlowCompleteness.lean) characterize long-run regulation exactly. |
| A compact K carrying a continuous mass-action semiflow | [`Solves.invariant_iff_balanced` and `Solves.polynomial_iff`](../CRNT/Design/Liouville.lean) identify invariant laws and characterize regulation by a single polynomial test per tolerance. |
| Weak reversibility, positive limiting anchor and pointwise regulation on all positive trajectories | [`TimeRegulated.transfer_growth` and `polynomial_setpoint`](../CRNT/Design/StationaryMoments.lean) give stationary convergence for continuous outputs of at most exponential growth, including all polynomials. |
| A conservative mass-action network, such a flow solving its ODE on K, and zero mean for every invariant flow probability | [`conservative_flow_transfer`](../CRNT/Design/ConservativeFlowTransfer.lean) gives vanishing stationary mean uniformly across classes whose reachable count densities all lie in K. |
| Zero mean for every probability satisfying the polynomial Liouville equations on K | [`complete`](../CRNT/Design/RobustnessTransfer.lean) gives approximate polynomial tests at every accuracy. These control both [time averages](../CRNT/Design/LongRunOutput.lean) and stationary means. |
| Weak reversibility and a positive limiting anchor, allowing unbounded count classes | [`weakly_reversible_transfer`](../CRNT/Design/WeaklyReversibleTransfer.lean) gives stationary transfer for bounded continuous outputs satisfying the polynomial criterion on the permanence band. |
| A polynomial with drift at most −g² on that band | [`Localized.concentration`](../CRNT/Design/WeaklyReversibleTransfer.lean) bounds stationary deviations of g, even for unbounded g. |

All stochastic statements concern the volume-scaled mass-action chain with
falling factorial propensities. They concern stationary laws. They do not bound
the time to reach stationarity.

## Actual invariant probabilities

For a compact metrizable state space, a continuous forward semiflow Φ and a
continuous centered output h, Lean proves the equivalence of three statements.

1. Every probability μ preserved by each forward time map has ∫ h dμ = 0.
2. The averages T⁻¹ ∫₀ᵀ h(Φₜ x) dt tend to zero uniformly in x.
3. h is in the uniform closure of the real span of differences
   f(x) − f(Φₛ x) for continuous f and s ≥ 0.

On nonempty K, `Forward.exists_invariant` also supplies an invariant probability.
A difference integrates along an orbit to two endpoint integrals of length s.
For the converse, averaging h − h ∘ Φₜ over t approximates h whenever the
time average vanishes. [The separation argument](../CRNT/Design/DynamicalCompleteness.lean)
uses Hahn–Banach and Riesz–Markov–Kakutani to turn failure of a one-sided
bound into a separating probability. Invariance is equality of pushforward
measures. The `Forward` structure uses real time with the composition law
restricted to nonnegative times. An extension constant before zero suffices.

For a conservative network, the [direct transfer proof](../CRNT/Design/ConservativeFlowTransfer.lean)
uses the finite-time law of large numbers. Compactness makes the transition
estimate uniform in the initial density for each fixed time. Stationary
averaging then cancels each time difference up to an error tending to zero.
The uniform closure argument extends the result to h. This avoids exchanging
infinite-time and large-volume limits. The user supplies a compact nonnegative
region with a continuous solving flow and a stationary law on a qualifying
class. Weak reversibility is unnecessary for this implication.

## Polynomial certificates and finite-size error

Write Dp = ∇p · F for the mass-action field F. A probability on K is
`Balanced` when ∫ Dp dμ = 0 for every polynomial p. [`Solves.balanced`](../CRNT/Design/ConservativeFlowTransfer.lean)
proves this for every invariant probability of a solving flow on K.
[The converse](../CRNT/Design/Liouville.lean) holds on every compact K
carrying such a continuous solving semiflow. No reversibility is needed.

The key [transport estimate](../CRNT/Design/LieTransport.lean) applies to
any bounded linear map Q that vanishes on polynomial drifts. Iterating the
integral equation for a transported polynomial p gives

    ‖Q(p ∘ Φₜ − p)‖ ≤ 2 ‖Q‖ A binom(m+n,n) (d M t)ⁿ.

Here d and M bound the degree and size of the field, while m and A depend
on p. [Polynomial growth estimates](../CRNT/Design/LieGrowth.lean) allow
the same short interval 2dMt < 1 for every p. Taking n to infinity, then
using Stone–Weierstrass and subdividing time, gives invariance on all
continuous functions. Taking Q to be integration proves the converse.
Taking Q to be the quotient by the closed space of polynomial drifts
identifies that space with the closed span of flow differences. Thus on
such K uniform regulation is equivalent to finding, for every ε > 0,
**one** polynomial p with |h − Dp| < ε throughout K.

For continuous h on the ambient concentration space and compact K,
`Regulated` means ∫ h dμ = 0 for every balanced probability on K. The exact
criterion is that for every ε > 0 there exist polynomials p and q satisfying

    Dp ≤  h + ε     and     Dq ≤ −h + ε     on K.

The tests can differ. The proof gives no degree bound or search algorithm.
On a set carrying no balanced probability the universal condition is vacuous.

For fixed tests at slack ε ≥ 0, the results give

    |time average of h on a solution segment in K| ≤ ε + A/T
    |stationary mean of h at density n/V|         ≤ ε + B/V.

The second bound assumes a probability solving the chemical master equation
with all its mass in K and V ≥ 1. The constants depend on the tests.
Only exact certificates directly yield the stated inverse-time and
inverse-volume rates at zero slack. The [generator identity](../CRNT/Design/PolynomialDrift.lean)
holds for every count, including counts at which some reactions are disabled.

    Lᵥ[p(·/V)](n) = Dp(n/V) + Eₚ(n/V, 1/V)/V

Here Eₚ is continuous, hence bounded on K × [0,1].

## From individual trajectories to unbounded classes

For weakly reversible networks with a finite nonempty species set and a
continuous h, [`timeRegulated_iff`](../CRNT/Design/DeterministicTransfer.lean)
equates pointwise convergence of the average of h to zero on **every**
positive forward solution with the single-test criterion on **every**
compact subset of the positive orthant. Even a noninvariant compact subset
fits inside a [common compact positive trapping region](../CRNT/Persistence/UnconditionalWRPersistence.lean).
On that region dominated convergence gives zero mean under every invariant
law, hence uniform regulation. In reverse, each positive solution stays in
a compact positive region, where endpoint terms divided by T vanish.


Assume a finite nonempty species set, weak reversibility and count anchors
o(V) with o(V)/V tending to a strictly positive vector. The
[stationary permanence theorem](../CRNT/Stochastic/StationaryPermanence/GeneralStationary.lean)
yields a fixed positive band [a,b] for every coordinate and exponentially
small outside mass for all sufficiently large V. The band can be chosen
before choosing the output. [`Bound.localize`](../CRNT/Design/StationaryLocalization.lean)
shifts each test below zero inside a larger box and extends it by zero.
Jumps entering from outside have the favorable sign. The additional cost is
at most C V times the outside mass, absorbed into the inverse-volume bound.
This avoids assumptions about moments of arbitrary unbounded outputs.

For |h(z)| ≤ A exp(B ∑ᵢ zᵢ) on nonnegative densities,
[`rate_growth`](../CRNT/Design/StationaryMoments.lean) proves absolute
summability and the bound ε + D/V on the full stationary mean error if
the two tests exist at slack ε on every positive band. Above a fixed
multiple of V, the per-state bound exp(−∑ᵢ nᵢ) absorbs both output growth
and a factor V. This controls the error from clipping the observable.
Every polynomial satisfies the growth condition. With pointwise regulation
one can choose arbitrarily small positive slack, giving convergence without
a specified rate. Exact tests give the inverse-volume rate.

For the stronger inequality Dp ≤ −g², testing the bounded loss min(1,g²)
gives, for every δ > 0 and all sufficiently large V,

    Prπ(|g(n/V)| ≥ δ) ≤ D / (V min(1,δ²)).

The theorem includes existence of a stationary law on the anchored class and
applies to every such law. Concentration in probability alone gives no bound
on the untruncated second moment. A signed mean near zero alone gives no
concentration guarantee.

## Checked examples

- [Dimerization](../CRNT/Examples/DimerRobustness.lean) uses 2X ⇌ Y with unit
  rates and x + 2y = 3. The drift of (x − 1)² equals −(4x + 6)(x − 1)².
  Lean bounds its time average and constructs a stationary law with mean
  squared error O(1/V) at each positive integer volume, anchored at (V,V).
- [Open nonlinear network](../CRNT/Examples/OpenRobustness.lean) uses
  ∅ ⇌ X ⇌ 2X with rates (3,1,1,3) in order of forward and reverse arrows.
  The deterministic field is 3(1 − x²). The two pairs cannot simultaneously
  balance. Lean proves stationary concentration near one for every positively
  anchored family without a stationary distribution formula.
  `mean_square` also gives E[(n/V − 1)²] ≤ D/V without truncation.
  The audit uses D(−x/3) = x² − 1 to prove deterministic regulation of
  x² and transfer its setpoint one to the stationary raw second moment.

Run `lake build test.DynamicalRobustnessAudit` for the
[axiom checks and regression examples](../test/DynamicalRobustnessAudit.lean).

## Remaining questions

1. Can one limit the deterministic hypothesis to trajectories selected by
   a given family of anchored classes? Which invariant laws can actually
   arise as large-volume limits?
2. Can we bound the degree needed at tolerance ε and compute the constants
   and volume threshold from a supplied certificate?
3. Which networks outside weak reversibility admit both the compact trapping
   regions and stationary tail estimates needed for this argument?
