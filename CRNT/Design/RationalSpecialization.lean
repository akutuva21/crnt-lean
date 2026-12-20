import CRNT.Design.RealHypersurface
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Specialization of rational-function solutions

Choose representatives for the variable images. Recursively clear the
denominators of each equation and of the inequation. A single nonvanishing
polynomial then suffices to select a simultaneous real specialization.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial
noncomputable section

variable {V U K : Type} [Field K] [Algebra ℝ K]


private theorem clear_eval (ι : MvPolynomial V ℝ →ₐ[ℝ] K) (f : MvPolynomial U ℝ →ₐ[ℝ] K)
    (a b : U → MvPolynomial V ℝ) (hb : ∀ i, b i ≠ 0)
    (hf : ∀ i, ι (a i) = f (X i) * ι (b i))
    (q : MvPolynomial U ℝ) :
    ∃ c d : MvPolynomial V ℝ, d ≠ 0 ∧
      ι c = f q * ι d ∧
      ∀ t : V → ℝ, (∀ i, eval t (b i) ≠ 0) →
        eval t c = eval (fun i => eval t (a i) / eval t (b i)) q * eval t d := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    refine ⟨C r,1,one_ne_zero,?_,fun t _ => by simp⟩
    rw [map_one,mul_one]
    change ι (algebraMap ℝ _ r) = f (algebraMap ℝ _ r)
    rw [ι.commutes, f.commutes]
  | add q r iq ir =>
    obtain ⟨c,d,hd,he,ht⟩ := iq
    obtain ⟨u,v,hv,hg,hw⟩ := ir
    refine ⟨c*v + u*d, d*v, mul_ne_zero hd hv, ?_, ?_⟩
    · simp only [map_add,map_mul,he,hg]
      ring
    · intro t h
      simp only [map_add,map_mul,ht t h,hw t h]
      ring
  | mul_X q i ih =>
    obtain ⟨c,d,hd,he,ht⟩ := ih
    refine ⟨c*a i,d*b i,mul_ne_zero hd (hb i),?_,?_⟩
    · simp only [map_mul,he,hf]
      ring
    · intro t h
      simp only [map_mul,ht t h,eval_X]
      have := h i
      field_simp

/-- Transfer for purely transcendental fields over ℝ, with arbitrarily many
parameters and any finite list of equations. -/
theorem rational_transfer {I : Type} [Fintype I]
    (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ) [Fintype U]
    (ι : MvPolynomial V ℝ →ₐ[ℝ] K) (inj : Function.Injective ι)
    (f : MvPolynomial U ℝ →ₐ[ℝ] K)
    (rep : ∀ i, ∃ a b, b ≠ 0 ∧ ι a = f (X i) * ι b)
    (hf : ∀ i, f (F i) = 0) (hp : f p ≠ 0) :
    ∃ x : U → ℝ, (∀ i, eval x (F i) = 0) ∧ eval x p ≠ 0 := by
  choose a b bn h using rep
  choose c d hd hc ht using clear_eval ι f a b bn h
  have cp : c p ≠ 0 := (map_ne_zero_iff _ inj).mp (by
    rw [hc]
    exact mul_ne_zero hp ((map_ne_zero_iff _ inj).mpr (hd p)))
  have H : c p * (∏ i, b i) * (∏ i, d (F i)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero cp (Finset.prod_ne_zero_iff.mpr fun i _ => bn i))
      (Finset.prod_ne_zero_iff.mpr fun i _ => hd _)
  obtain ⟨t,hne⟩ : ∃ t : V → ℝ, eval t (c p * (∏ i, b i) * (∏ i, d (F i))) ≠ 0 := by
    by_contra! hn
    exact H (MvPolynomial.funext fun t => by rw [hn,map_zero])
  simp only [map_mul,map_prod,mul_ne_zero_iff,Finset.prod_ne_zero_iff,
    Finset.mem_univ,forall_const] at hne
  refine ⟨fun i => eval t (a i) / eval t (b i),fun i => ?_,fun hz => ?_⟩
  · have heq := ht (F i) t hne.1.2
    have hzero : c (F i) = 0 := inj (by rw [hc,hf,zero_mul,map_zero])
    rw [hzero,map_zero] at heq
    exact (mul_eq_zero.mp heq.symm).resolve_right (hne.2 i)
  · exact hne.1.1 (by rw [ht p t hne.1.2,hz,zero_mul])
open IntermediateField

/-- The remaining case has just one genuinely algebraic generator over the
rational function field on the transcendence basis. -/
def BranchTransfer (U : Type) : Prop :=
  ∀ (q : MvPolynomial U ℝ) (B : Type) [Field B] [Algebra ℝ B] [IsFormallyReal B]
    (s : Set B), IsTranscendenceBasis ℝ ((↑) : s → B) →
    ∀ a : B, a ∉ adjoin ℝ s →
      ∀ f : MvPolynomial U ℝ →ₐ[ℝ] B,
        (∀ i, f (X i) ∈ adjoin (adjoin ℝ s) {a}) →
        f q = 0 → ∃ x : U → ℝ, eval x q = 0

private theorem primitive_cover {T B : Type} [Field T] [Field B] [Algebra T B]
    [CharZero T] [Algebra.IsAlgebraic T B] [Fintype U] (x : U → B) :
    ∃ a : B, ∀ i, x i ∈ adjoin T {a} := by
  let E := adjoin T (Set.range x)
  have : FiniteDimensional T E := finiteDimensional_adjoin
    (fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral)
  obtain ⟨a,ha⟩ := Field.exists_primitive_element T E
  refine ⟨E.val a,fun i => ?_⟩
  let y : E := ⟨x i,subset_adjoin T _ (Set.mem_range_self i)⟩
  have hy : y ∈ adjoin T {a} := by rw [ha]; trivial
  obtain ⟨r,s,he⟩ := (mem_adjoin_simple_iff T y).mp hy
  apply (mem_adjoin_simple_iff T _).mpr
  refine ⟨r,s,?_⟩
  change E.val y = _
  rw [he,map_div₀,Polynomial.aeval_algHom_apply,Polynomial.aeval_algHom_apply]

theorem weak_iff_branch [Fintype U] :
    WeakRealNullstellensatz U ↔ BranchTransfer U := by
  rw [weak_iff_point]
  constructor
  · exact fun h q B _ _ _ _ _ _ _ f _ => h q B f
  intro h q B _ _ _ f hf
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis ℝ B
  have ht := hs.isAlgebraic_field
  rw [Subtype.range_coe] at ht
  have : CharZero (adjoin ℝ s) := charZero_of_injective_algebraMap (algebraMap ℝ _).injective
  obtain ⟨a,ha⟩ := primitive_cover (T := adjoin ℝ s) (f ∘ X)
  by_cases hn : a ∈ adjoin ℝ s
  · have he : adjoin (adjoin ℝ s) {a} = ⊥ :=
      adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨⟨a,hn⟩,rfl⟩)
    rw [he] at ha
    let ι : MvPolynomial s ℝ →ₐ[ℝ] B := aeval ((↑) : s → B)
    have inj : Function.Injective ι := hs.1
    have rep (i : U) : ∃ r t, t ≠ 0 ∧ ι r = f (X i) * ι t := by
      obtain ⟨u,hu⟩ := mem_bot.mp (ha i)
      change (u : B) = f (X i) at hu
      have hu' : f (X i) ∈ adjoin ℝ s := hu ▸ u.property
      obtain ⟨r,t,hq⟩ := (mem_adjoin_iff ℝ _).mp hu'
      change f (X i) = ι r / ι t at hq
      by_cases hzero : t = 0
      · exact ⟨0,1,one_ne_zero,by simp [hq,hzero]⟩
      exact ⟨r,t,hzero,((eq_div_iff ((map_ne_zero_iff _ inj).mpr hzero)).mp hq).symm⟩
    obtain ⟨x,hx,_⟩ := rational_transfer (fun _ : Unit => q) 1 ι inj f rep
      (fun _ => hf) (by simp)
    exact ⟨x,hx ()⟩
  exact h q B s hs a hn f ha hf

theorem all_iff_branch :
    (∀ (V J : Type) [Fintype V] [Fintype J], RealNullstellensatz V J) ↔
      ∀ (V : Type) [Fintype V], BranchTransfer V := by
  rw [all_iff_weak]
  exact ⟨fun h V _ => weak_iff_branch.mp (h V), fun h V _ => weak_iff_branch.mpr (h V)⟩

end
end CRNT.RatioClosure.RealCertificate
