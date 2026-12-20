import CRNT.Stochastic.StationaryPermanence.ConservativeStationary
import CRNT.Stochastic.StationaryPermanence.GeneralStationary

/-!
# Axiom audit and concrete non-vacuity tests for exponential stationary permanence

Verifies:
1. `#print axioms` for the conservative and general stationary permanence theorems
   (`conservative_stationary_permanence`, `exists_strictBand`, `band_mass_exp_small`,
   `boundary_lift_exists`, `uniformized_local_tracking`, `bounded_box_boundary_exclusion`,
   `exists_uniform_descent_word`, `level_bound_of_resetRows`, `upper_tail_of_resetRows`,
   `summable_exitRate_of_level_bound`, `exists_discounted_balanced_subprob`,
   `hasSum_one_of_discounted_resetRows`, `exists_unique_stationary_of_resetRows`,
   `general_stationary_permanence_of_resetRows`) contain only standard Lean axioms
   (`propext`, `Classical.choice`, `Quot.sound`).
2. Concrete non-vacuity on:
   * the symmetric reversible pair `A ⇌ B`;
   * the non-complex-balanced 3-species conservative weakly reversible network
     `A + B ⇌ 2B`, `A + C ⇌ 2C`, `B ⇌ C` with rates `(1, 1, 1, 1, 2, 1)` (which has positive
     deficiency, lacks product-form stationary distributions, and has an absorbing all-`A`
     boundary class approached within one molecule by the anchored class).
-/

open CRNT CRNT.Network CRNT.Network.StationaryPermanence

#print axioms CRNT.Network.StationaryPermanence.exists_strictBand
#print axioms CRNT.Network.StationaryPermanence.band_mass_exp_small
#print axioms CRNT.Network.StationaryPermanence.boundary_lift_exists
#print axioms CRNT.Network.StationaryPermanence.conservative_stationary_permanence
#print axioms CRNT.Network.StationaryPermanence.uniformized_local_tracking
#print axioms CRNT.Network.StationaryPermanence.bounded_box_boundary_exclusion
#print axioms CRNT.Network.StationaryPermanence.exists_uniform_descent_word
#print axioms CRNT.Network.StationaryPermanence.level_bound_of_resetRows
#print axioms CRNT.Network.StationaryPermanence.upper_tail_of_resetRows
#print axioms CRNT.Network.StationaryPermanence.summable_exitRate_of_level_bound
#print axioms CRNT.Network.StationaryPermanence.exists_discounted_balanced_subprob
#print axioms CRNT.Network.StationaryPermanence.hasSum_one_of_discounted_resetRows
#print axioms CRNT.Network.StationaryPermanence.exists_unique_stationary_of_resetRows
#print axioms CRNT.Network.StationaryPermanence.general_stationary_permanence_of_resetRows
#print axioms CRNT.Network.StationaryPermanence.resetRowsHypothesis_of_weaklyReversible
#print axioms CRNT.Network.StationaryPermanence.general_stationary_permanence_network
#print axioms CRNT.Network.StationaryPermanence.general_stationary_permanence

namespace StationaryPermanenceAudit

/-- Helper: a single species basis complex `e_s`. -/
private def basisComplex {S : Type} [DecidableEq S] (s : S) : Complex S :=
  fun q => if q = s then 1 else 0

/-- Example 1: Symmetric reversible pair `A ⇌ B` on `Fin 2`. -/
private def revPairNet : Network (Fin 2) where
  R := Fin 2
  fintypeR := inferInstance
  decEqR := inferInstance
  reaction
    | 0 => ⟨basisComplex 0, basisComplex 1⟩
    | 1 => ⟨basisComplex 1, basisComplex 0⟩

private theorem revPair_weaklyReversible : revPairNet.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨(1 : Fin 2), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(0 : Fin 2), rfl, rfl⟩

private theorem isPInvariant_of_reactions {S : Type} [Fintype S] [DecidableEq S]
    (N : Network S) (w : S → ℝ) (h : ∀ r : N.R, ∑ q, w q * N.reactionVector r q = 0) :
    N.IsPInvariant w := by
  intro v hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨r, rfl⟩; exact h r
  · simp
  · intro x y _ _ hx hy
    have : ∑ q, w q * (x + y) q = (∑ q, w q * x q) + ∑ q, w q * y q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun q _ => by simp [mul_add]
    linarith
  · intro c x _ hx
    have : ∑ q, w q * (c • x) q = c * ∑ q, w q * x q := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [this, hx, mul_zero]

private theorem revPair_conservative : revPairNet.IsConservative := by
  refine ⟨fun _ => 1, isPInvariant_of_reactions _ _ fun r => ?_, fun _ => zero_lt_one⟩
  fin_cases r <;> simp [revPairNet, basisComplex, reactionVector, Reaction.vector]

private def revPairRates : revPairNet.RateConstants :=
  ⟨fun _ => 1, fun _ => zero_lt_one⟩

/-- Concrete instantiation of `conservative_stationary_permanence` on `A ⇌ B`. -/
theorem revPair_target : Target revPairNet revPairRates :=
  conservative_stationary_permanence (Fin 2) revPairNet revPair_weaklyReversible
    revPair_conservative revPairRates

/-- Example 2: Non-complex-balanced 3-species conservative weakly reversible network
`A + B ⇌ 2B`, `A + C ⇌ 2C`, `B ⇌ C` on `Fin 3` (`0 = A, 1 = B, 2 = C`) with rates
`(1, 1, 1, 1, 2, 1)`. -/
private def threeSpeciesNet : Network (Fin 3) where
  R := Fin 6
  fintypeR := inferInstance
  decEqR := inferInstance
  reaction
    | 0 => ⟨fun i => if i = 0 ∨ i = 1 then 1 else 0, fun i => if i = 1 then 2 else 0⟩
    | 1 => ⟨fun i => if i = 1 then 2 else 0, fun i => if i = 0 ∨ i = 1 then 1 else 0⟩
    | 2 => ⟨fun i => if i = 0 ∨ i = 2 then 1 else 0, fun i => if i = 2 then 2 else 0⟩
    | 3 => ⟨fun i => if i = 2 then 2 else 0, fun i => if i = 0 ∨ i = 2 then 1 else 0⟩
    | 4 => ⟨basisComplex 1, basisComplex 2⟩
    | 5 => ⟨basisComplex 2, basisComplex 1⟩

private theorem threeSpecies_weaklyReversible : threeSpeciesNet.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨(1 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(0 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(3 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(2 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(5 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(4 : Fin 6), rfl, rfl⟩

private theorem threeSpecies_conservative : threeSpeciesNet.IsConservative := by
  refine ⟨fun _ => 1, isPInvariant_of_reactions _ _ fun r => ?_, fun _ => zero_lt_one⟩
  fin_cases r <;>
    (rw [Fin.sum_univ_three];
     simp [threeSpeciesNet, basisComplex, reactionVector, Reaction.vector]) <;>
    norm_num

private def threeSpeciesRates : threeSpeciesNet.RateConstants :=
  ⟨fun (r : Fin 6) => if r = 4 then 2 else 1, fun r => by split_ifs <;> norm_num⟩

/-- Concrete instantiation of `conservative_stationary_permanence` on the non-complex-balanced
3-species network `A + B ⇌ 2B`, `A + C ⇌ 2C`, `B ⇌ C`. -/
theorem threeSpecies_target : Target threeSpeciesNet threeSpeciesRates :=
  conservative_stationary_permanence (Fin 3) threeSpeciesNet threeSpecies_weaklyReversible
    threeSpecies_conservative threeSpeciesRates

/-- Example 3: Unbounded 1-species Schlögl-type weakly reversible network
`0 ⇌ A`, `2A ⇌ 3A` with incompatible equilibrium ratios (rates `1, 2, 3, 1`). -/
private def schloglNet : Network (Fin 1) where
  R := Fin 4
  fintypeR := inferInstance
  decEqR := inferInstance
  reaction
    | 0 => ⟨fun _ => 0, fun _ => 1⟩
    | 1 => ⟨fun _ => 1, fun _ => 0⟩
    | 2 => ⟨fun _ => 2, fun _ => 3⟩
    | 3 => ⟨fun _ => 3, fun _ => 2⟩

private theorem schlogl_weaklyReversible : schloglNet.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨(1 : Fin 4), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(0 : Fin 4), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(3 : Fin 4), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(2 : Fin 4), rfl, rfl⟩

private def schloglRates : schloglNet.RateConstants :=
  ⟨fun (r : Fin 4) => match r with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 1,
    fun r => by fin_cases r <;> norm_num⟩

/-- Unconditional instantiation of `general_stationary_permanence` on the unbounded Schlögl network. -/
theorem schlogl_target : Target schloglNet schloglRates :=
  general_stationary_permanence (Fin 1) schloglNet schlogl_weaklyReversible schloglRates

/-- Example 4: Coupled 2-species unbounded weakly reversible network
`0 ⇌ A`, `A + B ⇌ 2B`, `B ⇌ 2A` on `Fin 2` (`0 = A, 1 = B`). -/
private def coupledUnboundedNet : Network (Fin 2) where
  R := Fin 6
  fintypeR := inferInstance
  decEqR := inferInstance
  reaction
    | 0 => ⟨fun _ => 0, basisComplex 0⟩
    | 1 => ⟨basisComplex 0, fun _ => 0⟩
    | 2 => ⟨fun _ => 1, fun i => if i = 1 then 2 else 0⟩
    | 3 => ⟨fun i => if i = 1 then 2 else 0, fun _ => 1⟩
    | 4 => ⟨basisComplex 1, fun i => if i = 0 then 2 else 0⟩
    | 5 => ⟨fun i => if i = 0 then 2 else 0, basisComplex 1⟩

private theorem coupledUnbounded_weaklyReversible : coupledUnboundedNet.WeaklyReversible := by
  intro r
  fin_cases r
  · exact Relation.ReflTransGen.single ⟨(1 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(0 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(3 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(2 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(5 : Fin 6), rfl, rfl⟩
  · exact Relation.ReflTransGen.single ⟨(4 : Fin 6), rfl, rfl⟩

private def coupledUnboundedRates : coupledUnboundedNet.RateConstants :=
  ⟨fun (r : Fin 6) => match r with | 0 => 1 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 2 | 5 => 1,
    fun r => by fin_cases r <;> norm_num⟩

/-- Unconditional instantiation of `general_stationary_permanence` on the coupled 2-species
unbounded network. -/
theorem coupledUnbounded_target : Target coupledUnboundedNet coupledUnboundedRates :=
  general_stationary_permanence (Fin 2) coupledUnboundedNet
    coupledUnbounded_weaklyReversible coupledUnboundedRates

end StationaryPermanenceAudit
