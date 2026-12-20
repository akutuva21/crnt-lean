import CRNT.Design.RealTransfer
import CRNT.Design.RatioGrid

/-!
# Reduction to the weak real Nullstellensatz for one polynomial

Combine all equations and an inverse for the target into a single sum of
squares. In the reverse direction, a refutation in the extended variables
implies a certificate in the original ring via formally real fields.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial
noncomputable section

/-- If a hypersurface has no real point, minus one is a sum of squares
modulo its equation. -/
def WeakRealNullstellensatz (U : Type) : Prop :=
  ∀ p : MvPolynomial U ℝ, (∀ x : U → ℝ, eval x p ≠ 0) →
    Certificate (fun _ : Unit => p) 1

variable {U I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ)

theorem of_violation (hc : Certificate (fun _ : Unit => violation F p) 1) :
    Certificate F p := by
  apply (field_iff F p).mpr
  intro B _ _ _ f hf
  by_contra hn
  let x : Option U → B := fun i => i.elim (f p)⁻¹ (f ∘ X)
  let g : MvPolynomial (Option U) ℝ →ₐ[ℝ] B := aeval x
  have hg (q : MvPolynomial U ℝ) : g (rename some q) = f q := by
    unfold g
    rw [aeval_rename, show x ∘ some = f ∘ X from rfl, ← aeval_unique f]
  have he : g (violation F p) = 0 := by
    have hi : g (X none) = (f p)⁻¹ := by rw [show g = aeval x from rfl, aeval_X]; rfl
    simp only [violation, map_add, map_pow, map_sub, map_one, map_mul, map_sum, hi, hg, hf]
    simp [hn]
  exact one_ne_zero (α := B) ((map_one g).symm.trans
    ((field_iff _ _).mp hc B g (fun _ => he)))

theorem of_weak [Fintype U] (h : WeakRealNullstellensatz (Option U)) :
    RealNullstellensatz U I := by
  intro G q he
  apply of_violation
  apply h
  intro x
  obtain ⟨n,hn⟩ := exists_nat_gt ‖x‖
  exact (grid_iff _ _).mp ((exhaustive G q).mpr he n) x hn.le

/-- Equivalence across all finite variable and equation types. -/
theorem all_iff_weak :
    (∀ (V J : Type) [Fintype V] [Fintype J], RealNullstellensatz V J) ↔
      ∀ (V : Type) [Fintype V], WeakRealNullstellensatz V := by
  constructor
  · intro h V _ q hn
    apply h V Unit
    intro x hx
    exact (hn x (hx ())).elim
  · intro h V J _ _
    exact of_weak (h (Option V))

/-- Specialize just one equation and no inequations. -/
theorem weak_iff_point :
    WeakRealNullstellensatz U ↔
      ∀ (q : MvPolynomial U ℝ) (B : Type) [Field B] [Algebra ℝ B] [IsFormallyReal B]
        (f : MvPolynomial U ℝ →ₐ[ℝ] B), f q = 0 → ∃ x : U → ℝ, eval x q = 0 := by
  constructor
  · intro h q B _ _ _ f hf
    by_contra! hn
    exact one_ne_zero (α := B) ((map_one f).symm.trans
      ((field_iff _ _).mp (h q hn) B f (fun _ => hf)))
  · intro h q hn
    apply (field_iff _ _).mpr
    intro B _ _ _ f hf
    obtain ⟨x,hx⟩ := h q B f (hf ())
    exact (hn x hx).elim

/-- A polynomial parametrization suffices for specialization, even with
transcendental parameter values. -/
theorem chart {V : Type} (G : I → MvPolynomial U ℝ)
    (cover : ∀ (B : Type) [Field B] [Algebra ℝ B] [IsFormallyReal B]
      (f : MvPolynomial U ℝ →ₐ[ℝ] B), (∀ i, f (G i) = 0) →
      ∃ (g : MvPolynomial U ℝ →ₐ[ℝ] MvPolynomial V ℝ)
        (t : MvPolynomial V ℝ →ₐ[ℝ] B), (∀ i, g (G i) = 0) ∧ f = t.comp g) :
    Certificate G p ↔ ∀ x : U → ℝ, (∀ i, eval x (G i) = 0) → eval x p = 0 := by
  refine ⟨Certificate.sound, fun h => (field_iff G p).mpr ?_⟩
  intro B _ _ _ f hf
  obtain ⟨g,t,hg,rfl⟩ := cover B f hf
  have he : g p = 0 := by
    apply MvPolynomial.funext
    intro y
    let k := (aeval y).comp g
    have hk (q : MvPolynomial U ℝ) : eval y (g q) = eval (k ∘ X) q := by
      rw [← aeval_eq_eval, ← aeval_eq_eval, ← aeval_unique k]
      rfl
    rw [map_zero,hk]
    exact h _ (fun i => by rw [← hk,hg,map_zero])
  rw [AlgHom.comp_apply,he,map_zero]

/-- Polynomial graphs may have arbitrarily many free parameters. -/
theorem graph {V : Type} (r : I → MvPolynomial V ℝ) (q : MvPolynomial (I ⊕ V) ℝ) :
    let G := fun i => X (Sum.inl i) - rename Sum.inr (r i)
    Certificate G q ↔ ∀ x : I ⊕ V → ℝ, (∀ i, eval x (G i) = 0) → eval x q = 0 := by
  intro G
  apply chart (V := V)
  intro B _ _ _ f hf
  let g : MvPolynomial (I ⊕ V) ℝ →ₐ[ℝ] MvPolynomial V ℝ :=
    aeval (Sum.elim r X)
  have he : g.comp (rename Sum.inr) = AlgHom.id ℝ (MvPolynomial V ℝ) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [g]
  have hr (i : I) : g (rename Sum.inr (r i)) = r i :=
    DFunLike.congr_fun he (r i)
  refine ⟨g,f.comp (rename Sum.inr),?_,?_⟩
  · intro i
    unfold G
    rw [map_sub, hr]
    simp [g]
  · apply MvPolynomial.algHom_ext
    rintro (i|j)
    · have h := hf i
      simp only [G,map_sub,sub_eq_zero] at h
      simpa [g] using h
    · simp [g]

end
end CRNT.RatioClosure.RealCertificate
