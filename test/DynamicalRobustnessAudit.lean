import CRNT.Design.ConservativeFlowTransfer
import CRNT.Examples.DimerRobustness
import CRNT.Examples.OpenRobustness

/-! Regression checks for flow completeness and deterministic-to-stochastic transfer. -/

open CRNT CRNT.Dynamical Filter
open scoped Topology

namespace DynamicalAudit

/-- A constant positive output cannot have zero mean on a fixed orbit. -/
example (φ : Forward Unit) : ¬ φ.UniformZero 1 := by
  obtain ⟨μ,hp,hi⟩ := φ.exists_invariant
  intro h
  have he := (φ.uniform_iff 1).mp h μ hp hi
  simp at he

/-- The open-network result applies at an explicit anchor for all large real volumes. -/
example : ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
    let law := Network.StationaryPermanence.InvariantOn Examples.OpenRobustness.net
      (Examples.OpenRobustness.net.volumeScale Examples.OpenRobustness.k V hv)
      (fun _ => ⌊V⌋₊)
    (∃ π, law π) ∧ ∀ π, law π → ∀ δ : ℝ, 0 < δ →
      (∑' n, if δ ≤ |(n () : ℝ) / V - 1| then π n else 0) ≤
        (D / V) / min 1 (δ^2) :=
  Examples.OpenRobustness.concentration (o := fun V _ => ⌊V⌋₊) (x := fun _ => 1)
    (fun _ => one_pos) (fun _ => tendsto_nat_floor_div_atTop)

open CRNT.Examples.OpenRobustness MvPolynomial

/-- The open-network output x² has time average one. Its centered value
is exactly the drift of −x/3. -/
theorem second_moment_time : TimeRegulated net k (fun x => x () ^ 2 - 1) := by
  apply (timeRegulated_iff wr (by fun_prop)).mpr
  intro U _ _ ε he
  refine ⟨C (-(1/3 : ℝ)) * X (),fun x _ => ?_⟩
  have hi : drift net k (C (-(1/3 : ℝ)) * X ()) x = x () ^ 2 - 1 := by
    simp [drift,Dynamical.slope,Network.massActionVectorField_apply,Fin.sum_univ_four,
      Network.massActionRate,k,Complex.massActionMonomial,Network.reactionVector,Reaction.vector]
    ring
  rw [hi, sub_self, abs_zero]
  exact he

/-- Check the full route from deterministic time averages to the raw
second moment, including existence and summability at large volumes. -/
example {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := Network.StationaryPermanence.InvariantOn net (net.volumeScale k V hv)
        (fun _ => ⌊V⌋₊)
      (∃ π, law π) ∧ ∀ π, law π →
        Summable (fun n => π n * ((n () : ℝ) / V)^2) ∧
        |(∑' n, π n * ((n () : ℝ) / V)^2) - 1| < ε := by
  have hr : TimeRegulated net k (fun x => eval x (X () ^ 2) - 1) := by
    simpa using second_moment_time
  simpa only [mean,density,map_pow,eval_X] using
    polynomial_setpoint (X () ^ 2) 1 hr wr (x := fun _ => 1) (o := fun V _ => ⌊V⌋₊)
      (fun _ => one_pos) (fun _ => tendsto_nat_floor_div_atTop) he

end DynamicalAudit

/-- info: 'CRNT.Dynamical.lower_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.lower_iff

/-- info: 'CRNT.Dynamical.setpoint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.setpoint_iff

/-- info: 'CRNT.Dynamical.Forward.uniform_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Forward.uniform_iff

/-- info: 'CRNT.Dynamical.Forward.closure_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Forward.closure_iff

/-- info: 'CRNT.Dynamical.along' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.along

/-- info: 'CRNT.Dynamical.generatorExpansion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.generatorExpansion

/-- info: 'CRNT.Dynamical.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.complete

/-- info: 'CRNT.Dynamical.time_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.time_bound

/-- info: 'CRNT.Dynamical.Regulated.time_average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Regulated.time_average

/-- info: 'CRNT.Dynamical.stationary_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.stationary_bound

/-- info: 'CRNT.Dynamical.Regulated.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Regulated.transfer

/-- info: 'CRNT.Dynamical.localize_wr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.localize_wr

/-- info: 'CRNT.Dynamical.Localized.rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Localized.rate

/-- info: 'CRNT.Dynamical.Localized.concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Localized.concentration

/-- info: 'CRNT.Dynamical.weakly_reversible_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.weakly_reversible_transfer

/-- info: 'CRNT.Dynamical.Solves.balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Solves.balanced

/-- info: 'CRNT.Dynamical.conservative_flow_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.conservative_flow_transfer

/-- info: 'CRNT.Examples.Dimerization.time_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.Dimerization.time_loss

/-- info: 'CRNT.Examples.Dimerization.stationary_loss' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.Dimerization.stationary_loss

/-- info: 'CRNT.Examples.OpenRobustness.no_complex_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.OpenRobustness.no_complex_balance

/-- info: 'CRNT.Examples.OpenRobustness.concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.OpenRobustness.concentration

/-- info: 'CRNT.Dynamical.Forward.exists_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Forward.exists_invariant

/-- info: 'CRNT.Dynamical.Major.step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Major.step

/-- info: 'CRNT.Dynamical.Solves.transport_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Solves.transport_eq

/-- info: 'CRNT.Dynamical.Solves.invariant_iff_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Solves.invariant_iff_balanced

/-- info: 'CRNT.Dynamical.Solves.closures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Solves.closures

/-- info: 'CRNT.Dynamical.Solves.polynomial_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Solves.polynomial_iff

/-- info: 'CRNT.Dynamical.Forward.uniform_of_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.Forward.uniform_of_pointwise

/-- info: 'CRNT.Dynamical.TimeRegulated.approximate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.TimeRegulated.approximate

/-- info: 'CRNT.Dynamical.timeRegulated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.timeRegulated_iff

/-- info: 'CRNT.Dynamical.TimeRegulated.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.TimeRegulated.transfer

/-- info: 'CRNT.Dynamical.polynomial_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.polynomial_growth

/-- info: 'CRNT.Dynamical.rate_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.rate_growth

/-- info: 'CRNT.Dynamical.TimeRegulated.transfer_growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.TimeRegulated.transfer_growth

/-- info: 'CRNT.Dynamical.polynomial_setpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Dynamical.polynomial_setpoint

/-- info: 'CRNT.Network.weaklyReversible_compact_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.weaklyReversible_compact_flow

/-- info: 'CRNT.Examples.OpenRobustness.mean_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.OpenRobustness.mean_square

/-- info: 'DynamicalAudit.second_moment_time' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DynamicalAudit.second_moment_time
