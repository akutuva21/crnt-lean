import CRNT.Design.RealSpecialization
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Ring.IsFormallyReal

/-!
# Real Nullstellensatz and specialization in formally real extensions
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial

variable {U I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ)

omit [Fintype I] in
/-- In one variable a single nonzero constraint suffices for integrality. -/
theorem algebraic_one [Unique U] {j : I} (hne : F j ≠ 0) : AlgebraicSystem F := by
  intro i
  rw [Subsingleton.elim i default]
  let f := Ideal.Quotient.mkₐ ℝ (Ideal.span (Set.range F))
  apply IsAlgebraic.isIntegral
  refine ⟨uniqueAlgEquiv ℝ U (F j), (map_ne_zero_iff _ (uniqueAlgEquiv ℝ U).injective).mpr hne, ?_⟩
  change Polynomial.aeval ((f ∘ X) default) _ = 0
  rw [Polynomial.aeval_def, eval₂_uniqueAlgEquiv, ← aeval_def, ← aeval_unique f]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr Ideal.mem_span_range_self

theorem zero_certificate (h : p = 0) : Certificate F p := by
  exact ⟨1,0,fun _ => 0,fun _ => 0, by simp [h]⟩

/-- Unconditional real Nullstellensatz for one variable, any finite family. -/
theorem univariate (U I : Type) [Unique U] [Fintype I] : RealNullstellensatz U I := by
  intro G q h
  by_cases hn : ∃ i, G i ≠ 0
  · obtain ⟨i,hi⟩ := hn
    exact (algebraic_nullstellensatz G q (algebraic_one G hi)).mpr h
  push Not at hn
  apply zero_certificate
  apply MvPolynomial.funext
  intro x
  rw [h x (by simp [hn]), map_zero]

/-- Lift the finite sum term by term through a quotient map. -/
private theorem lift_squares {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Surjective f) {s : S} (hs : IsSumSq s) :
    ∃ t : R, IsSumSq t ∧ f t = s := by
  induction hs with
  | zero => exact ⟨0,.zero,map_zero f⟩
  | sq_add a _ ih =>
    obtain ⟨b,rfl⟩ := hf a
    obtain ⟨t,ht,rfl⟩ := ih
    exact ⟨_,.sq_add b ht,by rw [map_add,map_mul]⟩

theorem formally_real_quotient (P : Ideal (MvPolynomial U ℝ)) (hr : RealIdeal P) :
    IsFormallyReal (MvPolynomial U ℝ ⧸ P) := by
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs he
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t,ht,rfl⟩ := lift_squares (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective hs
  rw [← map_mul, ← map_add, Ideal.Quotient.eq_zero_iff_mem] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hr x t ht (by rwa [sq]))

variable {A K : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]

private theorem clear_squares (A : Type) [CommRing A] [IsDomain A] [Algebra A K]
    [IsFractionRing A K] {s : K} (hs : IsSumSq s) :
    ∃ d t : A, d ≠ 0 ∧ IsSumSq t ∧ s = algebraMap A K t / (algebraMap A K d)^2 := by
  let f := algebraMap A K
  induction hs with
  | zero => exact ⟨1,0,one_ne_zero,.zero,by simp⟩
  | sq_add a _ ih =>
    obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective A a
    obtain ⟨d,t,hd,ht,rfl⟩ := ih
    have hc' := nonZeroDivisors.ne_zero hc
    have hn : f c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hc'
    have hm : f d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr hd
    refine ⟨c*d,_,mul_ne_zero hc' hd,
      (IsSumSq.mul_self (b*d)).add ((IsSumSq.mul_self c).mul ht), ?_⟩
    simp only [map_add, map_mul]
    unfold f at hn hm
    field_simp

/-- A formally real domain has a formally real fraction field. -/
theorem real_fraction (A K : Type) [CommRing A] [IsDomain A] [IsFormallyReal A]
    [Field K] [Algebra A K] [IsFractionRing A K] : IsFormallyReal K := by
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs he
  obtain ⟨b,c,hc,rfl⟩ := IsFractionRing.div_surjective A a
  obtain ⟨d,t,hd,ht,rfl⟩ := clear_squares A hs
  have hinj := IsFractionRing.injective A K
  have hn := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hc)
  have hm := (map_ne_zero_iff _ hinj).mpr hd
  have h : (b*d)*(b*d) + c*c*t = 0 := by
    apply hinj
    simp only [map_add,map_mul,map_zero]
    field_simp at he
    linear_combination he
  have hz := IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (b*d))
    ((IsSumSq.mul_self c).mul ht) h
  have hb := (mul_eq_zero.mp (mul_self_eq_zero.mp hz)).resolve_right hd
  simp [hb]

/-- Finite certificates characterize validity in all formally real extension
fields. This is unconditional even for positive-dimensional systems. -/
theorem field_iff :
    Certificate F p ↔
      ∀ (B : Type) [Field B] [Algebra ℝ B] [IsFormallyReal B],
        ∀ f : MvPolynomial U ℝ →ₐ[ℝ] B, (∀ i, f (F i) = 0) → f p = 0 := by
  constructor
  · rintro ⟨m,k,g,q,h⟩ B _ _ _ f hf
    have e := congrArg f h
    simp only [map_add,map_pow,map_sum,map_mul,hf,mul_zero,Finset.sum_const_zero] at e
    have he := IsFormallyReal.eq_zero_of_add_right
      (show IsSumSq ((f p ^ m)^2) by rw [sq]; exact IsSumSq.mul_self _)
      (IsSumSq.sum_sq _ (fun i => f (g i))) e
    exact Classical.byContradiction fun hn => pow_ne_zero 2 (pow_ne_zero m hn) he
  · intro h
    apply (real_prime_iff F p).mpr
    intro P hp hr hle
    let D := MvPolynomial U ℝ ⧸ P
    have : IsFormallyReal D := formally_real_quotient P hr
    have : IsFormallyReal (FractionRing D) := real_fraction D _
    let f := (IsScalarTower.toAlgHom ℝ D (FractionRing D)).comp (Ideal.Quotient.mkₐ ℝ P)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply IsFractionRing.injective D (FractionRing D)
    rw [map_zero]
    apply h _ f
    intro i
    change algebraMap D _ (Ideal.Quotient.mk P (F i)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.mem_span_range_self (x := i))),map_zero]

/-- The remaining specialization problem. Preserve one inequation and the
finite equations, without requiring an embedding of the field into ℝ. -/
def Transfer (U I : Type) : Prop :=
  ∀ (G : I → MvPolynomial U ℝ) (q : MvPolynomial U ℝ)
    (B : Type) [Field B] [Algebra ℝ B] [IsFormallyReal B]
    (f : MvPolynomial U ℝ →ₐ[ℝ] B), (∀ i, f (G i) = 0) → f q ≠ 0 →
    ∃ x : U → ℝ, (∀ i, eval x (G i) = 0) ∧ eval x q ≠ 0

theorem nullstellensatz_iff_transfer :
    RealNullstellensatz U I ↔ Transfer U I := by
  constructor
  · intro h G q B _ _ _ f hf hn
    by_contra! he
    exact hn ((field_iff G q).mp (h G q he) B f hf)
  · intro h G q he
    apply (field_iff G q).mpr
    intro B _ _ _ f hf
    by_contra hn
    obtain ⟨x,hx,hne⟩ := h G q B f hf hn
    exact hne (he x hx)

/-- All positive monomial ratio questions for every one-species network,
including the identically zero vector field. The lifted certificate itself
lives in four variables. -/
theorem one_species {S : Type} [Unique S] [Fintype S] [DecidableEq S]
    (N : Network S) (κ : N.RateConstants) (a b : Complex S) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      ((¬ Certificate (liftSystem (N.steadyStatePolynomial κ)) 1) ∧ RatioCert N κ a b) := by
  by_cases hn : ∃ s, N.steadyStatePolynomial κ s ≠ 0
  · obtain ⟨s,hs⟩ := hn
    exact finite_ratio N κ (positive_of_algebraic (algebraic_one _ hs)) a b
  push Not at hn
  have hf : Feasible N κ := by
    refine ⟨fun _ => 1, fun _ => one_pos, fun s => ?_⟩
    rw [← N.eval_steadyStatePolynomial, hn, map_zero]
  refine ⟨fun h => ⟨fun hc => infeasible N κ hc hf, ?_⟩,
    fun h => ⟨hf,sound N κ a b hf h.2⟩⟩
  have he := (lift_iff _ _).mpr ((cross_iff N κ a b).mpr
    ((Affine.pinned_iff_no_counterexample N κ a b).mp h).2)
  have hz : cross a b = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0 : ℝ)) (fun _ => Set.Ioi_infinite 0)
    intro x hx
    rw [map_zero]
    exact he x (fun i => hx i (Set.mem_univ i)) (by simp [balances, hn])
  exact zero_certificate _ _ (by rw [hz,map_zero])

end CRNT.RatioClosure.RealCertificate
