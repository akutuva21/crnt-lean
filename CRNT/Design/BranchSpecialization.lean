import CRNT.Design.RationalSpecialization
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.RingTheory.Localization.Integral
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-!
# Specializing a simple algebraic extension

Only the minimal polynomial must acquire a real root. The other equations
follow by clearing their divisibility identities before specializing.
-/

namespace CRNT.RatioClosure.RealCertificate
open Polynomial
noncomputable section

variable {R T B U : Type} [CommRing R] [IsDomain R] [Algebra ℝ R]
  [Field T] [Algebra R T] [IsFractionRing R T]
  [Field B] [Algebra ℝ B] [Algebra T B] [Algebra R B]
  [IsScalarTower R T B] [IsScalarTower ℝ R B]

/-- A scalar denominator suffices for all coefficients of a polynomial. -/
private theorem clear_poly (R : Type) [CommRing R] [IsDomain R] [Algebra R T]
    [IsFractionRing R T] (p : T[X]) :
    ∃ (P : R[X]) (d : R), d ≠ 0 ∧ P.map (algebraMap R T) = C (algebraMap R T d) * p := by
  obtain ⟨d,hd,he⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) p
  refine ⟨_,d,nonZeroDivisors.ne_zero hd,he.trans ?_⟩
  rw [← smul_eq_C_mul, algebraMap_smul]

omit [Algebra R B] [IsScalarTower ℝ R B] in
private theorem clear_query (f : MvPolynomial U ℝ →ₐ[ℝ] B)
    (ι : R[X] →ₐ[ℝ] B) (A : U → R[X]) (b : U → R)
    (hb : ∀ i, b i ≠ 0)
    (he : ∀ i, ι (A i) = f (MvPolynomial.X i) * ι (C (b i)))
    (q : MvPolynomial U ℝ) :
    ∃ (P : R[X]) (d : R), d ≠ 0 ∧ ι P = f q * ι (C d) ∧
      ∀ g : R[X] →ₐ[ℝ] ℝ, (∀ i, g (C (b i)) ≠ 0) →
        g P = MvPolynomial.eval (fun i => g (A i) / g (C (b i))) q * g (C d) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨algebraMap ℝ _ r,1,one_ne_zero,?_,fun g _ => ?_⟩
    · rw [map_one,map_one,mul_one,ι.commutes]
      exact (f.commutes r).symm
    · rw [map_one,map_one,mul_one,g.commutes,MvPolynomial.eval_C]
      rfl
  | add _ _ ih jh =>
    obtain ⟨p,d,hd,hp,hg⟩ := ih
    obtain ⟨r,e,hr,ht,hu⟩ := jh
    refine ⟨p*C e + r*C d,d*e,mul_ne_zero hd hr,?_,?_⟩
    · simp only [map_mul,map_add,hp,ht]; ring
    · intro g hn
      simp only [map_mul,map_add,hg g hn,hu g hn]; ring
  | mul_X _ i ih =>
    obtain ⟨p,d,hd,hp,hg⟩ := ih
    refine ⟨p*A i,d*b i,mul_ne_zero hd (hb i),?_,?_⟩
    · simp only [map_mul,hp,he]; ring
    · intro g hn
      simp only [map_mul,hg g hn,MvPolynomial.eval_X]
      have := hn i
      field_simp

/-- A root is needed away from each specified nonzero denominator. -/
def RootAway (P : R[X]) : Prop :=
  ∀ d : R, d ≠ 0 → ∃ (φ : R →ₐ[ℝ] ℝ) (x : ℝ), φ d ≠ 0 ∧
    aevalTower φ x P = 0

/-- Specialize any polynomial relation by specializing a cleared minimal
polynomial. The quotient may have additional poles, included in the guard. -/
theorem rootAway_of_dvd {M P : R[X]} (hm : RootAway M)
    (T : Type) [Field T] [Algebra R T] [IsFractionRing R T]
    (h : M.map (algebraMap R T) ∣ P.map (algebraMap R T)) : RootAway P := by
  obtain ⟨q,hq⟩ := h
  obtain ⟨Q,e,he,hQ⟩ := clear_poly R q
  have hid : C e * P = M * Q := by
    apply Polynomial.map_injective _ (IsFractionRing.injective R T)
    rw [Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_C,hQ,hq]
    ring
  intro d hd
  obtain ⟨φ,x,hne,hx⟩ := hm (d*e) (mul_ne_zero hd he)
  rw [map_mul,mul_ne_zero_iff] at hne
  refine ⟨φ,x,hne.1,?_⟩
  have eq := congrArg (aevalTower φ x) hid
  rw [map_mul,map_mul,aevalTower_C,hx,zero_mul] at eq
  exact (mul_eq_zero.mp eq).resolve_left hne.2

/-- A transcendence basis gives real evaluations avoiding any single pole. -/
def Avoids (R : Type) [CommRing R] [Algebra ℝ R] : Prop :=
  ∀ d : R, d ≠ 0 → ∃ φ : R →ₐ[ℝ] ℝ, φ d ≠ 0

theorem odd_rootAway (h : Avoids R) {M : R[X]} (ho : Odd M.natDegree) : RootAway M := by
  intro d hd
  have hn : M ≠ 0 := fun he => by simp [he] at ho
  obtain ⟨φ,hφ⟩ := h _ (mul_ne_zero hd (leadingCoeff_ne_zero.mpr hn))
  rw [map_mul,mul_ne_zero_iff] at hφ
  have hdeg : (M.map φ.toRingHom).natDegree = M.natDegree :=
    natDegree_map_of_leadingCoeff_ne_zero _ hφ.2
  obtain ⟨x,hx⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (f := M.map φ.toRingHom)
    (hdeg.symm ▸ ho)
  rw [IsRoot.def,eval_map] at hx
  exact ⟨φ,x,hφ.1,hx⟩

/-- The only root question left after clearing all coordinates. -/
def Specializes (R T : Type) [CommRing R] [Algebra ℝ R] [Field T] [Algebra R T]
    [Algebra T B] (a : B) : Prop :=
  ∀ M : R[X], ∀ u : T, u ≠ 0 →
    M.map (algebraMap R T) = C u * minpoly T a → RootAway M

omit [Algebra ℝ B] [Algebra R B] [IsScalarTower ℝ R B] in
theorem specializes_of_odd (h : Avoids R) (T : Type) [Field T] [Algebra R T]
    [IsFractionRing R T] [Algebra T B] {a : B} (ho : Odd (minpoly T a).natDegree) :
    Specializes R T a := by
  intro M u hu hm
  apply odd_rootAway h
  rw [← natDegree_map_eq_of_injective (IsFractionRing.injective R T) M,hm,natDegree_C_mul hu]
  exact ho

omit [Algebra ℝ B] in
private theorem clear_coordinate (R : Type) [CommRing R] [IsDomain R]
    [Algebra R T] [IsFractionRing R T] [Algebra R B] [IsScalarTower R T B]
    {a y : B} (ha : IsAlgebraic T a) (hy : y ∈ IntermediateField.adjoin T {a}) :
    ∃ (A : R[X]) (b : R), b ≠ 0 ∧ aeval a A = y * algebraMap R B b := by
  change y ∈ (IntermediateField.adjoin T {a}).toSubalgebra at hy
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic ha,
    Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨p,hp⟩ := hy
  change aeval a p = y at hp
  obtain ⟨A,b,hb,he⟩ := clear_poly R p
  refine ⟨A,b,hb,?_⟩
  rw [← aeval_map_algebraMap T a A,he,map_mul,aeval_C,hp,
    ← IsScalarTower.algebraMap_apply R T B, mul_comm]

/-- Transfer an arbitrary number of coordinates in a simple extension. The
root condition refers only to the minimal polynomial, independent of q. -/
theorem transfer_of_specializes [Fintype U] {a : B} (ha : IsAlgebraic T a)
    (hs : Specializes R T a) (q : MvPolynomial U ℝ)
    (f : MvPolynomial U ℝ →ₐ[ℝ] B)
    (hf : ∀ i, f (MvPolynomial.X i) ∈ IntermediateField.adjoin T {a})
    (hq : f q = 0) : ∃ x : U → ℝ, MvPolynomial.eval x q = 0 := by
  choose A b hb he using fun i => clear_coordinate R ha (hf i)
  let ι : R[X] →ₐ[ℝ] B := (aeval a).restrictScalars ℝ
  have hi (i : U) : ι (A i) = f (MvPolynomial.X i) * ι (C (b i)) := by
    change aeval a (A i) = _ * aeval a (C (b i))
    rw [aeval_C,he]
  obtain ⟨P,d,hd,hP,hg⟩ := clear_query f ι A b hb hi q
  rw [hq,zero_mul] at hP
  have hdvd : minpoly T a ∣ P.map (algebraMap R T) :=
    minpoly.dvd T a (by rw [aeval_map_algebraMap]; exact hP)
  obtain ⟨M,u,hu,hm⟩ := clear_poly R (minpoly T a)
  have hn := (map_ne_zero_iff _ (IsFractionRing.injective R T)).mpr hu
  have hroot : RootAway P := by
    apply rootAway_of_dvd (hs M _ hn hm) T
    rw [hm]
    apply dvd_trans _ hdvd
    exact ⟨C (algebraMap R T u)⁻¹, by
      rw [mul_right_comm, ← map_mul, mul_inv_cancel₀ hn, map_one, one_mul]⟩
  obtain ⟨φ,t,hn',ht⟩ := hroot _ (mul_ne_zero hd (Finset.prod_ne_zero_iff.mpr
    (fun i (_ : i ∈ Finset.univ) => hb i)))
  simp only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,forall_const] at hn'
  rw [hg _ (fun i => by rw [aevalTower_C]; exact hn'.2 i),aevalTower_C] at ht
  exact ⟨_,(mul_eq_zero.mp ht).resolve_right hn'.1⟩

open IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

theorem avoids_basis (s : Set B) (hs : IsTranscendenceBasis ℝ ((↑) : s → B)) :
    Avoids (Algebra.adjoin ℝ s) := by
  have e := hs.1.aevalEquiv
  rw [Subtype.range_coe] at e
  intro d hd
  have hn : e.symm d ≠ 0 := (map_ne_zero_iff _ e.symm.injective).mpr hd
  obtain ⟨t,ht⟩ : ∃ t : s → ℝ, MvPolynomial.eval t (e.symm d) ≠ 0 := by
    by_contra! h
    exact hn (MvPolynomial.funext fun t => by rw [h,map_zero])
  refine ⟨(MvPolynomial.aeval t).comp e.symm.toAlgHom, ?_⟩
  rw [AlgHom.comp_apply,MvPolynomial.aeval_eq_eval]
  exact ht

/-- Only even-degree algebraic extensions require further specialization. -/
def EvenRoots : Prop :=
  ∀ (K : Type) [Field K] [Algebra ℝ K] [IsFormallyReal K]
    (s : Set K), IsTranscendenceBasis ℝ ((↑) : s → K) →
    ∀ a : K, a ∉ adjoin ℝ s → Even (minpoly (adjoin ℝ s) a).natDegree →
      Specializes (Algebra.adjoin ℝ s) (adjoin ℝ s) a

theorem branch_of_even (h : EvenRoots) [Fintype U] : BranchTransfer U := by
  intro q K _ _ _ s hs a ha f hf hq
  have ht := hs.isAlgebraic_field
  rw [Subtype.range_coe] at ht
  have halg : IsAlgebraic (adjoin ℝ s) a := Algebra.IsAlgebraic.isAlgebraic _
  apply transfer_of_specializes halg (R := Algebra.adjoin ℝ s) _ q f hf hq
  rcases Nat.even_or_odd (minpoly (adjoin ℝ s) a).natDegree with he|ho
  · exact h K s hs a ha he
  · exact specializes_of_odd (avoids_basis s hs) _ ho

theorem nullstellensatz_of_even (h : EvenRoots) [Fintype U] {I : Type} [Fintype I] :
    RealNullstellensatz U I :=
  all_iff_branch.mpr (fun _ _ => branch_of_even h) U I

end
end CRNT.RatioClosure.RealCertificate
