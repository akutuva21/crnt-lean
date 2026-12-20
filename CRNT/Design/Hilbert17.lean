import CRNT.Design.BranchSquares
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-!
# Equivalence of finite real Nullstellensatz and Hilbert's seventeenth problem

Both sides are propositions. Neither is assumed as an axiom. The reverse
direction uses a single quadratic equation and projection onto its scalar part.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial
noncomputable section

def Hilbert17 (V : Type) : Prop :=
  ∀ p : MvPolynomial V ℝ, (∀ x : V → ℝ, 0 ≤ eval x p) →
    ∃ d : MvPolynomial V ℝ, d ≠ 0 ∧ IsSumSq (p * d^2)

theorem hilbert17_of_finite (h : ∀ (U : Type) [Fintype U], Hilbert17 U)
    (V : Type) : Hilbert17 V := by
  intro p hp
  obtain ⟨n,f,hf,q,rfl⟩ := exists_fin_rename p
  have hn (x : Fin n → ℝ) : 0 ≤ eval x q := by
    have he := hp (Function.extend f x 0)
    rw [eval_rename,show Function.extend f x 0 ∘ f = x from funext (hf.extend_apply x 0)] at he
    exact he
  obtain ⟨d,hd,hs⟩ := h _ q hn
  refine ⟨rename f d,(map_ne_zero_iff _ (rename_injective f hf)).mpr hd,?_⟩
  rw [← map_pow,← map_mul]
  exact map_squares (rename f).toRingHom hs

theorem rationalSquares_of_hilbert17 {V R : Type} [CommRing R] [Algebra ℝ R]
    (e : MvPolynomial V ℝ ≃ₐ[ℝ] R) (h : Hilbert17 (Option V)) : RationalSquares R := by
  let E := (optionEquivLeft ℝ V).trans (Polynomial.mapAlgEquiv e)
  intro P hp
  have hn (x : Option V → ℝ) : 0 ≤ eval x (E.symm P) := by
    let g := (aeval x).comp E.symm.toAlgHom
    let φ := g.comp Polynomial.CAlgHom
    have he : g = Polynomial.aevalTower φ (g Polynomial.X) := by
      apply Polynomial.algHom_ext'
      · ext r
        exact (Polynomial.aevalTower_C φ _ r).symm
      · rw [Polynomial.aevalTower_X]
    rw [← aeval_eq_eval]
    change 0 ≤ g P
    rw [he]
    exact hp _ _
  obtain ⟨d,hd,hs⟩ := h _ hn
  refine ⟨E d,(map_ne_zero_iff _ E.injective).mpr hd,?_⟩
  have he : IsSumSq (E (E.symm P * d^2)) := map_squares E.toAlgHom.toRingHom hs
  rwa [map_mul,map_pow,AlgEquiv.apply_symm_apply] at he

theorem nullstellensatz_of_hilbert17 (h : ∀ (V : Type) [Fintype V], Hilbert17 V)
    {U I : Type} [Fintype U] [Fintype I] : RealNullstellensatz U I := by
  apply nullstellensatz_of_squares
  intro K _ _ s hs
  have e := hs.1.aevalEquiv
  rw [Subtype.range_coe] at e
  exact rationalSquares_of_hilbert17 e (hilbert17_of_finite h _)

private theorem split_squares {R : Type} [CommRing R] (p : R)
    {z : QuadraticAlgebra R (-p) 0} (hs : IsSumSq z) :
    ∃ a b : R, IsSumSq a ∧ IsSumSq b ∧ z.re = a - p*b := by
  induction hs with
  | zero => exact ⟨0,0,.zero,.zero,by simp⟩
  | sq_add w _ ih =>
    obtain ⟨a,b,ha,hb,he⟩ := ih
    refine ⟨_,_,.sq_add w.re ha,.sq_add w.im hb,?_⟩
    rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul, he]
    ring

/-- A sum-of-squares identity modulo Y² + p gives a rational square sum
for p. Nonvanishing of the denominator uses a real evaluation with p ≠ 0. -/
private theorem project_squares {U : Type} (p : MvPolynomial U ℝ) (hp : p ≠ 0)
    (m : ℕ) {z : QuadraticAlgebra (MvPolynomial U ℝ) (-p) 0} (hs : IsSumSq z)
    (he : algebraMap _ _ ((p^m)^2) + z = 0) :
    ∃ d : MvPolynomial U ℝ, d ≠ 0 ∧ IsSumSq (p * d^2) := by
  obtain ⟨a,b,ha,hb,hz⟩ := split_squares p hs
  have hr := congrArg QuadraticAlgebra.re he
  rw [QuadraticAlgebra.re_add, QuadraticAlgebra.re_zero, hz] at hr
  change (p^m)^2 + (a - p*b) = 0 at hr
  have eq : (p^m)^2 + a = p*b := by linear_combination hr
  have hn : b ≠ 0 := by
    intro h
    rw [h,mul_zero] at eq
    apply hp
    apply MvPolynomial.funext
    intro x
    have ht := congrArg (eval x) eq
    rw [map_add,map_pow,map_pow,map_zero] at ht
    rw [map_zero]
    have ha' := (map_squares (eval x) ha).nonneg
    exact Classical.byContradiction fun hx =>
      (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (pow_ne_zero m hx)) ha')) ht
  refine ⟨b,hn,?_⟩
  rw [sq,← mul_assoc,← eq,sq]
  exact ((IsSumSq.mul_self _).add ha).mul hb

/-- Only the real Nullstellensatz for one equation in one extra variable
is used. The extra variable represents a square root of -p. -/
theorem hilbert17_of_nullstellensatz {U : Type}
    (h : RealNullstellensatz (Option U) Unit) : Hilbert17 U := by
  intro p hp
  by_cases hz : p = 0
  · exact ⟨1,one_ne_zero,by simp [hz]⟩
  let q : MvPolynomial (Option U) ℝ := rename some p
  let F : Unit → MvPolynomial (Option U) ℝ := fun _ => X none ^ 2 + q
  have hc : Certificate F q := by
    apply h
    intro x hx
    have he := hx ()
    simp only [F,q,map_add,map_pow,eval_X,eval_rename] at he
    rw [show q = rename some p from rfl,eval_rename]
    linarith [sq_nonneg (x none),hp (x ∘ some)]
  obtain ⟨m,k,g,r,he⟩ := hc
  let A := QuadraticAlgebra (MvPolynomial U ℝ) (-p) 0
  let ι := algebraMap (MvPolynomial U ℝ) A
  let f : MvPolynomial (Option U) ℝ →ₐ[ℝ] A :=
    aeval (Option.elim · QuadraticAlgebra.omega (ι ∘ X))
  have hq : f q = ι p := by
    unfold f q
    rw [aeval_rename]
    change aeval (ι ∘ X) p = _
    rw [aeval_algebraMap_apply,aeval_X_left]
    rfl
  have hf : f (F ()) = 0 := by
    change f (X none ^ 2 + q) = 0
    rw [map_add,map_pow,hq,show f (X none) = QuadraticAlgebra.omega by unfold f; rw [aeval_X]; rfl]
    rw [sq,QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
    simp [ι,A]
  have ht := congrArg f he
  rw [map_add,map_pow,map_pow,hq,Fintype.sum_unique (fun i : Unit => r i * F i),map_mul,hf,mul_zero] at ht
  apply project_squares p hz m (map_squares f.toRingHom (IsSumSq.sum_sq Finset.univ g))
  rw [map_pow,map_pow]
  exact ht

theorem all_iff_hilbert17 :
    (∀ (U I : Type) [Fintype U] [Fintype I], RealNullstellensatz U I) ↔
    (∀ (V : Type) [Fintype V], Hilbert17 V) :=
  ⟨fun h _ _ => hilbert17_of_nullstellensatz (h _ _),
   fun h _ _ _ _ => nullstellensatz_of_hilbert17 h⟩

end
end CRNT.RatioClosure.RealCertificate
