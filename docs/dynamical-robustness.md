# From deterministic time averages to stationary robustness

To test regulation of an output y at a setpoint c, take h = y − c. A steady-state
identity only controls constant trajectories. A long-run claim must also handle
recurrent trajectories and mixtures of invariant laws. For example, a periodic
orbit contributes its average over one period.

## Choosing a theorem

| Available evidence | Result |
|---|---|
| A continuous forward semiflow on a compact metrizable K | [`Forward.uniform_iff` and `Forward.closure_iff`](../CRNT/Design/FlowCompleteness.lean) characterize long-run regulation exactly. |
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
The reverse implication remains open in this formalization.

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

## Unbounded classes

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

Run `lake build test.DynamicalRobustnessAudit` for the
[axiom checks and regression examples](../test/DynamicalRobustnessAudit.lean).

## Remaining questions

1. Does polynomial balance imply flow invariance on every compact invariant
   mass-action region? One route is to approximate transported tests together
   with their derivatives along F. Uniform approximation of values alone does
   not justify passing derivatives through the limit.
2. Can the direct flow argument be localized to unbounded classes with
   finite-time tracking uniform over an inner band?
3. Which tail estimates suffice to transfer unbounded means and higher
   moments with quantitative error? Can the constants be computed from a
   supplied polynomial certificate?
