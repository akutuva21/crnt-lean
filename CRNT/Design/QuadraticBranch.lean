import CRNT.Design.UnivariateSquares
import CRNT.Design.Hilbert17

/-!
# Quadratic extensions and one free parameter

Complete the square to move the positivity question down to the parameter
ring. In one parameter this uses the unconditional univariate square theorem.
-/

namespace CRNT.RatioClosure.RealCertificate
open Polynomial
noncomputable section

theorem hilbert17_one (V : Type) [Unique V] : Hilbert17 V := by
  intro p hp
  let e := MvPolynomial.uniqueAlgEquiv ℝ V
  have hs : IsSumSq (e p) := by
    apply nonneg_univariate
    intro t
    let g := (aeval t).comp e.toAlgHom
    have he : g p = MvPolynomial.eval (g ∘ MvPolynomial.X) p := by
      rw [← MvPolynomial.aeval_eq_eval, ← MvPolynomial.aeval_unique g]
    have hn : 0 ≤ g p := he.symm ▸ hp _
    change 0 ≤ aeval t (e p) at hn
    simpa [aeval_def] using hn
  refine ⟨1,one_ne_zero,?_⟩
  have h : IsSumSq (e.symm (e p)) := map_squares e.symm.toAlgHom.toRingHom hs
  simpa using h

variable {R V : Type} [CommRing R] [IsDomain R] [Algebra ℝ R]

private theorem quadratic_squares (e : MvPolynomial V ℝ ≃ₐ[ℝ] R)
    (h : Hilbert17 V) {M : R[X]} (hdeg : M.natDegree = 2)
    (hn : ∀ (φ : R →ₐ[ℝ] ℝ) (t : ℝ), 0 ≤ aevalTower φ t (C M.leadingCoeff * M)) :
    ∃ D : R[X], D ≠ 0 ∧ IsSumSq (C M.leadingCoeff * M * D^2) := by
  let A := M.leadingCoeff
  let b := M.coeff 1
  let c := M.coeff 0
  have hA : A ≠ 0 := leadingCoeff_ne_zero.mpr (fun he => by simp [he] at hdeg)
  have hM : M = C c + C b * X + C A * X^2 := by
    have he := M.as_sum_range_C_mul_X_pow
    rw [hdeg] at he
    simpa [c,b,A,leadingCoeff,hdeg,Finset.sum_range_succ] using he
  let δ := A^2 * (4*A*c - b^2)
  have hδ (φ : R →ₐ[ℝ] ℝ) : 0 ≤ φ δ := by
    by_cases hz : φ A = 0
    · simp [δ,hz]
    have ht := hn φ (-φ b / (2 * φ A))
    change 0 ≤ aevalTower φ _ (C A * M) at ht
    rw [hM] at ht
    simp only [map_add,map_mul,map_pow,aevalTower_C,aevalTower_X] at ht
    have hd : 0 ≤ 4 * φ A * φ c - (φ b)^2 := by
      convert mul_nonneg (show (0:ℝ) ≤ 4 by norm_num) ht using 1
      field_simp
      <;> ring
    simpa [δ,map_ofNat] using mul_nonneg (sq_nonneg (φ A)) hd
  obtain ⟨d,hd,hs⟩ := h (e.symm δ) (fun x => by
    rw [← MvPolynomial.aeval_eq_eval]
    exact hδ ((MvPolynomial.aeval x).comp e.symm.toAlgHom))
  have hw : IsSumSq (e (e.symm δ * d^2)) := map_squares e.toAlgHom.toRingHom hs
  rw [map_mul,map_pow,AlgEquiv.apply_symm_apply] at hw
  have hD := (map_ne_zero_iff _ e.injective).mpr hd
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap ℝ R).injective
  refine ⟨C (2*A*e d),C_ne_zero.mpr (mul_ne_zero (mul_ne_zero two_ne_zero hA) hD),?_⟩
  let L := C (A * e d) * (C (2*A) * X + C b)
  have he : C A * M * C (2*A*e d)^2 = L*L + C (δ * e d ^ 2) := by
    rw [hM]
    simp only [L,δ,map_mul,map_pow,map_sub,map_ofNat]
    ring
  change IsSumSq (C A * M * C (2*A*e d)^2)
  rw [he]
  exact .sq_add L (map_squares C hw)

variable {T B : Type} [Field T] [Field B] [IsFormallyReal B] [Algebra T B]
    [Algebra R T] [IsFractionRing R T]

theorem specializes_quadratic (e : MvPolynomial V ℝ ≃ₐ[ℝ] R)
    (h : Hilbert17 V) {a : B} (ha : IsIntegral T a)
    (hd : (minpoly T a).natDegree = 2) : Specializes R T a := by
  intro M u hu hm
  have hdeg : M.natDegree = 2 := by
    rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R T) M,hm,natDegree_C_mul hu,hd]
  exact SignChange.rootAway e (sign_of_squares_at ha M u hu hm (quadratic_squares e h hdeg))

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

/-- Over a one-parameter function field, a quadratic generator requires no
transfer or positivity hypothesis. The number of output coordinates is arbitrary. -/
theorem quadratic_transfer [Algebra ℝ B] {U : Type} [Fintype U]
    (s : Set B) [Unique s] (hs : IsTranscendenceBasis ℝ ((↑) : s → B))
    (a : B) (hd : (minpoly (adjoin ℝ s) a).natDegree = 2)
    (q : MvPolynomial U ℝ) (f : MvPolynomial U ℝ →ₐ[ℝ] B)
    (hf : ∀ i, f (MvPolynomial.X i) ∈ adjoin (adjoin ℝ s) {a})
    (hq : f q = 0) : ∃ x : U → ℝ, MvPolynomial.eval x q = 0 := by
  have ht := hs.isAlgebraic_field
  rw [Subtype.range_coe] at ht
  have ha : IsAlgebraic (adjoin ℝ s) a := Algebra.IsAlgebraic.isAlgebraic _
  have e := hs.1.aevalEquiv
  rw [Subtype.range_coe] at e
  exact transfer_of_specializes ha (specializes_quadratic e (hilbert17_one s)
    ha.isIntegral hd) q f hf hq

end
end CRNT.RatioClosure.RealCertificate
