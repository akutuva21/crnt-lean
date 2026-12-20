import CRNT.Design.ActivityRows
import CRNT.Design.AffineRatioClosure
import CRNT.Design.ComplexCorank
import CRNT.Design.RatioGrid
import CRNT.Design.RealHypersurface
import CRNT.Design.RationalSpecialization
import CRNT.Design.RealNullstellensatzComplete
import CRNT.Examples.RealRatioSquares
import CRNT.Examples.RatioClosure
import CRNT.Examples.RatioIncompleteness

/-! Regression tests for the boundary between activity and concentration space. -/

open CRNT.ActivityRows

/-- Positive kernel membership alone does not give mass-action feasibility.
The row [1,-1,1] annihilates (1,2,1), but never (1,x,x²). -/
example : (1 : ℝ) - 2 + 1 = 0 ∧ ∀ x : ℝ, 0 < 1 - x + x^2 := by
  constructor
  · norm_num
  intro x
  nlinarith [sq_nonneg (2 * x - 1)]

/-- A charge can survive a nonzero column change orthogonal to it. -/
example (A : (Fin 3 → ℝ) → Fin 2 → ℝ) (c : Fin 3 → ℝ)
    (h : Row A ![1,1] c) :
    Row (edit A 0 ![2,-2]) ![1,1] c ∧ ¬ Row (edit A 0 ![2,0]) ![1,1] c := by
  rw [h.edit_iff, h.edit_iff]
  norm_num [Fin.sum_univ_two]

/-- info: 'CRNT.Network.complexCorank_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.complexCorank_eq

/-- info: 'CRNT.Network.complexCorank_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Network.complexCorank_bounds

/-- info: 'CRNT.RatioClosure.free_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.free_pair

/-- info: 'CRNT.RatioClosure.stabilized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.stabilized

/-- info: 'CRNT.RatioClosure.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.sound

/-- info: 'CRNT.RatioClosure.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.canonical

/-- info: 'CRNT.RatioClosure.Presents.acr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Presents.acr

/-- info: 'CRNT.RatioClosure.Presents.crr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Presents.crr

/-- info: 'CRNT.RatioClosure.Presents.toric' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Presents.toric

/-- info: 'CRNT.ActivityRows.exists_row_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.exists_row_iff

/-- info: 'CRNT.ActivityRows.Row.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.obstruction

/-- info: 'CRNT.ActivityRows.Row.edit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.edit_iff

/-- info: 'CRNT.ActivityRows.Row.edit_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.edit_row

/-- info: 'CRNT.ActivityRows.Row.integrator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.integrator

/-- info: 'CRNT.ActivityRows.squared_error_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.squared_error_bound

/-- info: 'CRNT.ActivityRows.regulated_pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.regulated_pin

/-- info: 'CRNT.ActivityRows.Row.regulated_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.regulated_ratio

/-- info: 'CRNT.Examples.RatioClosure.Remark35.standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.Remark35.standard

/-- info: 'CRNT.Examples.RatioClosure.Remark35.exists_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.Remark35.exists_positive

/-- info: 'CRNT.Examples.RatioClosure.EnvZ.standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.EnvZ.standard

/-- info: 'CRNT.Examples.RatioClosure.EnvZ.exists_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.EnvZ.exists_positive

/-- info: 'CRNT.Examples.RatioClosure.EnvZ.yp_not_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.EnvZ.yp_not_first

/-- info: 'CRNT.Examples.RatioClosure.EnvZ.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioClosure.EnvZ.robust

/-- info: 'CRNT.ActivityRows.Row.minimal_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.minimal_columns

/-- info: 'CRNT.ActivityRows.Row.output_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.ActivityRows.Row.output_bound

/-- info: 'CRNT.RatioClosure.Affine.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.sound

/-- info: 'CRNT.RatioClosure.Affine.stabilized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.stabilized

/-- info: 'CRNT.RatioClosure.Affine.complete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.complete_iff

/-- info: 'CRNT.RatioClosure.Affine.complete_of_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.complete_of_witnesses

/-- info: 'CRNT.RatioClosure.Affine.stage_eq_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.stage_eq_map

/-- info: 'CRNT.RatioClosure.Affine.projected_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.projected_iff

/-- info: 'CRNT.RatioClosure.Affine.consistent_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.consistent_iff

/-- info: 'CRNT.RatioClosure.Affine.feasible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.feasible_iff

/-- info: 'CRNT.RatioClosure.Affine.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.complete

/-- info: 'CRNT.RatioClosure.Affine.ratio_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.ratio_iff

/-- info: 'CRNT.RatioClosure.Affine.steady_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.steady_iff

/-- info: 'CRNT.RatioClosure.Affine.pinned_iff_no_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.pinned_iff_no_counterexample

/-- info: 'CRNT.RatioClosure.Affine.acr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.acr_iff

/-- info: 'CRNT.Examples.RatioIncompleteness.presentation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.presentation

/-- info: 'CRNT.Examples.RatioIncompleteness.raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.raw

/-- info: 'CRNT.Examples.RatioIncompleteness.robust' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.robust

/-- info: 'CRNT.Examples.RatioIncompleteness.stalled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.stalled

/-- info: 'CRNT.Examples.RatioIncompleteness.affine_stalled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.affine_stalled

/-- info: 'CRNT.RatioClosure.Affine.cancel_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.cancel_balance

/-- info: 'CRNT.RatioClosure.Affine.Valid.factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.Valid.factor

/-- info: 'CRNT.RatioClosure.Affine.Valid.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.Valid.advance

/-- info: 'CRNT.RatioClosure.Affine.Valid.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.Affine.Valid.complete

/-- info: 'CRNT.Examples.RatioIncompleteness.seeded_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.seeded_valid

/-- info: 'CRNT.Examples.RatioIncompleteness.seeded_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RatioIncompleteness.seeded_complete

/-- info: 'CRNT.RatioClosure.RealCertificate.Certificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.Certificate.sound

/-- info: 'CRNT.RatioClosure.RealCertificate.lift_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.lift_iff

/-- info: 'CRNT.RatioClosure.RealCertificate.cross_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.cross_iff

/-- info: 'CRNT.RatioClosure.RealCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.sound

/-- info: 'CRNT.RatioClosure.RealCertificate.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.complete

/-- info: 'CRNT.RatioClosure.RealCertificate.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.weighted

/-- info: 'CRNT.RatioClosure.RealCertificate.bracket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.bracket

/-- info: 'CRNT.RatioClosure.RealCertificate.infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.infeasible

/-- info: 'CRNT.RatioClosure.RealCertificate.infeasible_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.infeasible_complete

/-- info: 'CRNT.RatioClosure.RealCertificate.grid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.grid_iff

/-- info: 'CRNT.RatioClosure.RealCertificate.exhaustive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.exhaustive

/-- info: 'CRNT.RatioClosure.RealCertificate.reference_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.reference_free

/-- info: 'CRNT.RatioClosure.RealCertificate.certificate_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.certificate_iff

open CRNT.RatioClosure.RealCertificate MvPolynomial

example (n : ℕ) : GridCheck (C 1 : MvPolynomial (Fin 1) ℝ) n := by
  refine ⟨_, Bound.const 1, 2, by decide, fun _ => ?_⟩
  norm_num

example : ¬ GridCheck (X 0 : MvPolynomial (Fin 1) ℝ) 0 := by
  intro h
  exact (grid_iff _ _).mp h 0 (by simp) (by simp)

/-- A repeated root may need a power even without auxiliary squares. -/
example : Certificate (fun _ : Fin 1 => (X 0 - C 1 : MvPolynomial (Fin 1) ℝ) ^ 2)
    (X 0 - C 1) := by
  refine ⟨1, 0, fun _ => 0, fun _ => 1, ?_⟩
  simp

/-- info: 'CRNT.RatioClosure.RealCertificate.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.separate

/-- info: 'CRNT.RatioClosure.RealCertificate.real_prime_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.real_prime_iff

/-- info: 'CRNT.RatioClosure.RealCertificate.scalar_of_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.scalar_of_integral

/-- info: 'CRNT.RatioClosure.RealCertificate.algebraic_nullstellensatz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.algebraic_nullstellensatz

/-- info: 'CRNT.RatioClosure.RealCertificate.positive_nullstellensatz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.positive_nullstellensatz

/-- info: 'CRNT.RatioClosure.RealCertificate.finite_exclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.finite_exclusion

/-- info: 'CRNT.RatioClosure.RealCertificate.finite_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.finite_ratio

/-- info: 'CRNT.RatioClosure.RealCertificate.field_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.field_iff

/-- info: 'CRNT.RatioClosure.RealCertificate.nullstellensatz_iff_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.nullstellensatz_iff_transfer

/-- info: 'CRNT.RatioClosure.RealCertificate.univariate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.univariate

/-- info: 'CRNT.RatioClosure.RealCertificate.one_species' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.one_species

/-- info: 'CRNT.RatioClosure.RealCertificate.all_iff_weak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.all_iff_weak

/-- info: 'CRNT.RatioClosure.RealCertificate.weak_iff_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.weak_iff_point

/-- info: 'CRNT.RatioClosure.RealCertificate.graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.graph

/-- info: 'CRNT.Examples.RealRatioSquares.every_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.Examples.RealRatioSquares.every_ratio

/-- info: 'CRNT.RatioClosure.RealCertificate.rational_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.rational_transfer

/-- info: 'CRNT.RatioClosure.RealCertificate.weak_iff_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.weak_iff_branch

/-- info: 'CRNT.RatioClosure.RealCertificate.all_iff_branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealCertificate.all_iff_branch

/-- info: 'CRNT.RatioClosure.RealClosed.exists_realClosed_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.exists_realClosed_extension

/-- info: 'CRNT.RatioClosure.RealClosed.exists_isRoot_of_sign_change' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.exists_isRoot_of_sign_change

/-- info: 'CRNT.RatioClosure.RealClosed.exists_one_var_qe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.exists_one_var_qe

/-- info: 'CRNT.RatioClosure.RealClosed.exists_elim_fin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.exists_elim_fin

/-- info: 'CRNT.RatioClosure.RealClosed.transfer_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.transfer_unconditional

/-- info: 'CRNT.RatioClosure.RealClosed.realNullstellensatz_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.realNullstellensatz_unconditional

/-- info: 'CRNT.RatioClosure.RealClosed.hilbert17_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.hilbert17_unconditional

/-- info: 'CRNT.RatioClosure.RealClosed.branchTransfer_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.branchTransfer_unconditional

/-- info: 'CRNT.RatioClosure.RealClosed.ratio_certificate_complete_unconditional' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms CRNT.RatioClosure.RealClosed.ratio_certificate_complete_unconditional
