import CRNT.Design.BranchSign

/-!
# A sum-of-squares obstruction to failure of specialization

In a formally real extension a square sum vanishing at the generator is
divisible by the square of its minimal polynomial. Descending on the
denominator rules out rational sums of squares with a simple such factor.
-/

namespace CRNT.RatioClosure.RealCertificate
open Polynomial
noncomputable section

variable {T B : Type} [Field T] [Field B] [Algebra T B] [IsFormallyReal B]

theorem map_squares {A D : Type} [CommRing A] [CommRing D]
    (f : A →+* D) {s : A} (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => rw [map_zero]; exact .zero
  | sq_add a _ ih => rw [map_add,map_mul]; exact .sq_add _ ih

theorem divide_squares (a : B) {P : T[X]} (hs : IsSumSq P) (hz : aeval a P = 0) :
    ∃ Q : T[X], IsSumSq Q ∧ P = minpoly T a ^ 2 * Q := by
  induction hs with
  | zero => exact ⟨0,.zero,by simp⟩
  | @sq_add r s hs ih =>
    rw [map_add,map_mul] at hz
    have hsq : IsSumSq (aeval a s) := map_squares (aeval a).toRingHom hs
    have hr := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _) hsq hz
    obtain ⟨u,hu⟩ := minpoly.dvd T a (mul_self_eq_zero.mp hr)
    obtain ⟨v,hv,he⟩ := ih (by rwa [hr,zero_add] at hz)
    exact ⟨_,.sq_add u hv,by rw [hu,he]; ring⟩

/-- An irreducible polynomial with a root in a formally real field cannot
occur to odd multiplicity in a nonzero polynomial sum of squares. -/
theorem no_simple_factor (a : B) (ha : IsIntegral T a) (k : T) (hk : k ≠ 0)
    (D : T[X]) (hd : D ≠ 0) : ¬ IsSumSq (C k * minpoly T a * D^2) := by
  intro hs
  have hm := minpoly.ne_zero ha
  obtain ⟨Q,hq,he⟩ := divide_squares a hs (by simp [minpoly.aeval])
  have hc : C k * D^2 = minpoly T a * Q := by
    apply mul_left_cancel₀ hm
    linear_combination he
  have hz := congrArg (aeval a) hc
  rw [map_mul,map_mul,aeval_C,map_pow,minpoly.aeval,zero_mul] at hz
  have hn := (map_ne_zero_iff _ (algebraMap T B).injective).mpr hk
  obtain ⟨E,hE⟩ := minpoly.dvd T a ((sq_eq_zero_iff).mp ((mul_eq_zero.mp hz).resolve_left hn))
  have hne : E ≠ 0 := fun h => hd (by rw [hE,h,mul_zero])
  have hq' : C k * minpoly T a * E^2 = Q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hm)
    rw [hE] at he
    linear_combination he
  exact no_simple_factor a ha k hk E hne (hq'.symm ▸ hq)
termination_by D.natDegree
decreasing_by
  rw [hE,natDegree_mul hm hne]
  exact Nat.lt_add_of_pos_left (minpoly.natDegree_pos ha)

variable {R : Type} [CommRing R] [IsDomain R] [Algebra ℝ R]

/-- Hilbert 17 in denominator-cleared form for one more variable over R.
This is a hypothesis, not an axiom or an imported decision procedure. -/
def RationalSquares (R : Type) [CommRing R] [Algebra ℝ R] : Prop :=
  ∀ P : R[X], (∀ (φ : R →ₐ[ℝ] ℝ) (t : ℝ), 0 ≤ aevalTower φ t P) →
    ∃ D : R[X], D ≠ 0 ∧ IsSumSq (P * D^2)

omit [IsDomain R] in
theorem sign_of_squares_at [Algebra R T] [IsFractionRing R T]
    {a : B} (ha : IsIntegral T a)
    (M : R[X]) (u : T) (hu : u ≠ 0)
    (hm : M.map (algebraMap R T) = C u * minpoly T a) :
    ((∀ (φ : R →ₐ[ℝ] ℝ) (t : ℝ), 0 ≤ aevalTower φ t (C M.leadingCoeff * M)) →
      ∃ D : R[X], D ≠ 0 ∧ IsSumSq (C M.leadingCoeff * M * D^2)) →
    SignChange M := by
  intro h
  by_contra hn
  have hpos : ∀ (φ : R →ₐ[ℝ] ℝ) (t : ℝ), 0 ≤ aevalTower φ t (C M.leadingCoeff * M) := by
    intro φ t
    rw [map_mul,aevalTower_C]
    by_contra! hneg
    let p := M.map φ.toRingHom
    have hlead : p.leadingCoeff = φ M.leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero φ.toRingHom
        (left_ne_zero_of_mul (ne_of_lt hneg))
    have ht (x : ℝ) : p.eval x = aevalTower φ x M := eval_map _ _
    have hp : 0 < p.natDegree := by
      rw [natDegree_map_of_leadingCoeff_ne_zero φ.toRingHom
        (left_ne_zero_of_mul (ne_of_lt hneg)),
        ← natDegree_map_eq_of_injective (IsFractionRing.injective R T) M,
        hm,natDegree_C_mul hu]
      exact minpoly.natDegree_pos ha
    have hdeg := natDegree_pos_iff_degree_pos.mp hp
    rcases mul_neg_iff.mp hneg with h'|h'
    · obtain ⟨x,hx⟩ := ((p.tendsto_atTop_of_leadingCoeff_nonneg hdeg
        (hlead.symm ▸ h'.1.le)).eventually (Filter.eventually_gt_atTop 0)).exists
      exact hn ⟨φ,t,x,h'.2,by rw [← ht]; exact hx⟩
    · obtain ⟨x,hx⟩ := ((p.tendsto_atBot_of_leadingCoeff_nonpos hdeg
        (hlead.symm ▸ h'.1.le)).eventually (Filter.eventually_lt_atBot 0)).exists
      exact hn ⟨φ,x,t,by rw [← ht]; exact hx,h'.2⟩
  obtain ⟨D,hd,hs⟩ := h hpos
  let f := algebraMap R T
  have hinj := IsFractionRing.injective R T
  have hm0 : M ≠ 0 := by
    intro he
    rw [he,Polynomial.map_zero] at hm
    exact (mul_ne_zero (C_ne_zero.mpr hu) (minpoly.ne_zero ha)) hm.symm
  have hne := (map_ne_zero_iff _ hinj).mpr (leadingCoeff_ne_zero.mpr hm0)
  have hD : D.map f ≠ 0 := fun hz => hd (Polynomial.map_injective _ hinj
    (hz.trans (Polynomial.map_zero f).symm))
  apply no_simple_factor a ha _ (mul_ne_zero hne hu) _ hD
  have he := map_squares (Polynomial.mapRingHom f) hs
  change IsSumSq (((C M.leadingCoeff * M) * D^2).map f) at he
  rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,Polynomial.map_pow] at he
  unfold f at he
  rw [hm] at he
  rw [map_mul,mul_assoc (C _) (C _)]
  exact he

open scoped IntermediateField.algebraAdjoinAdjoin

/-- Reduction of the unrestricted theorem to Hilbert 17 on polynomial
parameter rings with one distinguished variable. -/
theorem nullstellensatz_of_squares
    (h : ∀ (K : Type) [Field K] [Algebra ℝ K] (s : Set K),
      IsTranscendenceBasis ℝ ((↑) : s → K) → RationalSquares (Algebra.adjoin ℝ s))
    {U I : Type} [Fintype U] [Fintype I] : RealNullstellensatz U I := by
  apply nullstellensatz_of_even
  intro K _ _ _ s hs a _ _ M u hu hm
  have ht := hs.isAlgebraic_field
  rw [Subtype.range_coe] at ht
  have ha : IsIntegral (IntermediateField.adjoin ℝ s) a :=
    (Algebra.IsAlgebraic.isAlgebraic a).isIntegral
  have e := hs.1.aevalEquiv
  rw [Subtype.range_coe] at e
  exact SignChange.rootAway e (sign_of_squares_at ha M u hu hm (h K s hs _))

end
end CRNT.RatioClosure.RealCertificate
