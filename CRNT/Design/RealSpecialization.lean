import CRNT.Design.RealPrime
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Real specialization and a finite real Nullstellensatz

In a real domain over the reals, every integral element is a scalar.
This suffices for zero-dimensional systems, including nonreduced ones.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial
noncomputable section

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℝ A]

/-- The two-square consequence of formal reality suffices for algebraic elements. -/
def RealDomain (A : Type) [CommRing A] : Prop :=
  ∀ a b : A, a ^ 2 + b ^ 2 = 0 → a = 0

private theorem scalar_of_integral_algebra [Algebra.IsIntegral ℝ A]
    (hr : RealDomain A) (x : A) : ∃ r : ℝ, algebraMap ℝ A r = x := by
  let : Field A := (isField_of_isIntegral_of_isField' (S := A) (Field.toIsField ℝ)).toField
  let f : A →ₐ[ℝ] ℂ := IsAlgClosed.lift
  let z := f x
  refine ⟨z.re, ?_⟩
  have he : (x - algebraMap ℝ A z.re)^2 + (algebraMap ℝ A z.im)^2 = 0 := by
    apply f.toRingHom.injective
    change f _ = f 0
    rw [map_add, map_pow, map_sub, map_pow, f.commutes, f.commutes, map_zero]
    change (z - (z.re : ℂ))^2 + (z.im : ℂ)^2 = 0
    apply Complex.ext <;> simp [sq]
  exact (sub_eq_zero.mp (hr _ _ he)).symm

theorem scalar_of_integral (hr : RealDomain A) {x : A} (hx : IsIntegral ℝ x) :
    ∃ r : ℝ, algebraMap ℝ A r = x := by
  let B := integralClosure ℝ A
  have hb : RealDomain B := by
    intro a b h
    apply (show Function.Injective B.val from Subtype.val_injective)
    rw [map_zero]
    apply hr _ (B.val b)
    rw [← map_pow, ← map_pow, ← map_add, h, map_zero]
  obtain ⟨r,he⟩ := scalar_of_integral_algebra hb ⟨x,hx⟩
  exact ⟨r,congrArg B.val he⟩

variable {U I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ)

theorem real_quotient (P : Ideal (MvPolynomial U ℝ)) (hr : RealIdeal P) :
    RealDomain (MvPolynomial U ℝ ⧸ P) := by
  intro a b h
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_pow, ← map_pow, ← map_add, Ideal.Quotient.eq_zero_iff_mem] at h
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact hr _ _ (by rw [sq]; exact IsSumSq.mul_self _) h

/-- It suffices to test polynomial implications in real domains over ℝ. -/
theorem certificate_of_domains
    (h : ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℝ B], RealDomain B →
      ∀ f : MvPolynomial U ℝ →ₐ[ℝ] B, (∀ i, f (F i) = 0) → f p = 0) :
    Certificate F p := by
  apply (real_prime_iff F p).mpr
  intro P hp hr hle
  exact Ideal.Quotient.eq_zero_iff_mem.mp (h _ (real_quotient P hr)
    (Ideal.Quotient.mkₐ ℝ P) (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr
      (hle (Ideal.mem_span_range_self (x := i)))))

/-- Every coordinate of a solution is integral in every receiving algebra. -/
def AlgebraicSystem : Prop :=
  ∀ i, IsIntegral ℝ (Ideal.Quotient.mk (Ideal.span (Set.range F)) (X i))

omit [Fintype I] in
theorem algebraic_of_finite
    [Module.Finite ℝ (MvPolynomial U ℝ ⧸ Ideal.span (Set.range F))] :
    AlgebraicSystem F := fun _ => IsIntegral.of_finite ℝ _

theorem eval_of_integral (hr : RealDomain A)
    (f : MvPolynomial U ℝ →ₐ[ℝ] A) (hi : ∀ i, IsIntegral ℝ (f (X i))) :
    ∃ x : U → ℝ, ∀ q, f q = algebraMap ℝ A (eval x q) := by
  choose x hx using fun i => scalar_of_integral hr (hi i)
  refine ⟨x,fun q => ?_⟩
  have he : f = aeval (algebraMap ℝ A ∘ x) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [aeval_X]
    exact (hx i).symm
  rw [he, aeval_algebraMap_apply, aeval_eq_eval]

omit [Fintype I] in
theorem specialize (hs : AlgebraicSystem F) (hr : RealDomain A)
    (f : MvPolynomial U ℝ →ₐ[ℝ] A) (hf : ∀ i, f (F i) = 0) :
    ∃ x : U → ℝ, ∀ q, f q = algebraMap ℝ A (eval x q) := by
  have hker : Ideal.span (Set.range F) ≤ RingHom.ker f := by
    rw [Ideal.span_le]
    rintro _ ⟨i,rfl⟩
    exact hf i
  let g := Ideal.Quotient.liftₐ (Ideal.span (Set.range F)) f (fun _ ha => hker ha)
  have hi (i : U) : IsIntegral ℝ (f (X i)) := (hs i).map g
  exact eval_of_integral hr f hi

/-- Finite certificate completeness without any real transfer hypothesis. -/
theorem algebraic_nullstellensatz (hs : AlgebraicSystem F) :
    Certificate F p ↔ ∀ x : U → ℝ, (∀ i, eval x (F i) = 0) → eval x p = 0 := by
  refine ⟨Certificate.sound, fun h => certificate_of_domains F p ?_⟩
  intro B _ _ _ hr f hf
  obtain ⟨x,hx⟩ := specialize F hs hr f hf
  rw [hx, h x, map_zero]
  intro i
  apply (algebraMap ℝ B).injective
  rw [← hx, hf, map_zero]

/-- Only require integrality on the domain points surviving positivity.
An entire coordinate hyperplane may still lie in the unconstrained variety. -/
def PositiveAlgebraic (G : U → MvPolynomial U ℝ) : Prop :=
  ∀ (B : Type) [CommRing B] [IsDomain B] [Algebra ℝ B], RealDomain B →
    ∀ f : MvPolynomial U ℝ →ₐ[ℝ] B, (∀ i, f (G i) = 0) →
      (∀ i, ∃ u : B, f (X i) * u ^ 2 = 1) → ∀ i, IsIntegral ℝ (f (X i))

variable {G : U → MvPolynomial U ℝ}

theorem positive_of_algebraic (h : AlgebraicSystem G) : PositiveAlgebraic G := by
  intro B _ _ _ hr f hf _ i
  obtain ⟨x,hx⟩ := specialize G h hr f hf
  rw [hx]
  exact isIntegral_algebraMap

private theorem positive_scalar (hr : RealDomain A) (r : ℝ)
    (h : ∃ u : A, algebraMap ℝ A r * u ^ 2 = 1) : 0 < r := by
  obtain ⟨u,hu⟩ := h
  by_contra! hn
  apply one_ne_zero (α := A)
  apply hr _ (algebraMap ℝ A (Real.sqrt (-r)) * u)
  rw [mul_pow, ← map_pow, Real.sq_sqrt (neg_nonneg.mpr hn), map_neg, neg_mul, hu]
  ring

theorem positive_nullstellensatz [Fintype U] (hs : PositiveAlgebraic G) :
    Certificate (liftSystem G) (rename Sum.inl p) ↔
      ∀ x : U → ℝ, (∀ i, 0 < x i) → (∀ i, eval x (G i) = 0) → eval x p = 0 := by
  refine ⟨fun hc => (lift_iff G p).mpr hc.sound, fun h => certificate_of_domains _ _ ?_⟩
  intro B _ _ _ hr f hf
  let g := f.comp (rename (R := ℝ) (Sum.inl : U → U ⊕ U))
  have hg (i : U) : g (G i) = 0 := hf (.inl i)
  have hu (i : U) : ∃ u : B, g (X i) * u ^ 2 = 1 := by
    refine ⟨f (X (.inr i)), ?_⟩
    simpa only [liftSystem, g, AlgHom.comp_apply, rename_X, map_sub, map_one,
      map_mul, map_pow, sub_eq_zero] using hf (.inr i)
  obtain ⟨x,hx⟩ := eval_of_integral hr g (hs B hr g hg hu)
  have hp (i : U) : 0 < x i := by
    have hi := hu i
    rw [hx, eval_X] at hi
    exact positive_scalar hr _ hi
  change g p = 0
  rw [hx, h x hp, map_zero]
  intro i
  apply (algebraMap ℝ B).injective
  rw [← hx, hg, map_zero]

variable {S : Type} [Fintype S] [DecidableEq S] (N : Network S) (κ : N.RateConstants)

theorem positive_pairs (hs : PositiveAlgebraic (N.steadyStatePolynomial κ)) :
    PositiveAlgebraic (balances N κ) := by
  intro B _ _ _ hr f hf hu i
  let g := f.comp (rename (R := ℝ) (Prod.mk i.1))
  have hg (j : S) : ∃ u, g (X j) * u ^ 2 = 1 := by
    simpa only [g, AlgHom.comp_apply, rename_X] using hu (i.1,j)
  simpa only [g, AlgHom.comp_apply, rename_X] using
    hs B hr g (fun j => hf (i.1,j)) hg i.2

theorem finite_exclusion (hs : PositiveAlgebraic (N.steadyStatePolynomial κ)) :
    Certificate (liftSystem (N.steadyStatePolynomial κ)) 1 ↔ ¬ Feasible N κ := by
  refine ⟨infeasible N κ, fun hn => ?_⟩
  have h := (positive_nullstellensatz 1 hs).mpr (fun x hx hf =>
    (hn ⟨x,hx,fun i => by rw [← N.eval_steadyStatePolynomial]; exact hf i⟩).elim)
  simpa only [map_one] using h

/-- Finite real radical completeness from a single-copy algebraicity condition.
No real Nullstellensatz hypothesis and no chosen steady state. -/
theorem finite_ratio (hs : PositiveAlgebraic (N.steadyStatePolynomial κ)) (a b : Complex S) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      ((¬ Certificate (liftSystem (N.steadyStatePolynomial κ)) 1) ∧ RatioCert N κ a b) := by
  rw [finite_exclusion N κ hs,not_not]
  refine ⟨fun h => ⟨h.1, ?_⟩,fun ⟨hf,hc⟩ => ⟨hf,sound N κ a b hf hc⟩⟩
  exact (positive_nullstellensatz (cross a b) (positive_pairs N κ hs)).mpr
    ((lift_iff _ _).mpr ((cross_iff N κ a b).mpr
      ((Affine.pinned_iff_no_counterexample N κ a b).mp h).2))

end
end CRNT.RatioClosure.RealCertificate
