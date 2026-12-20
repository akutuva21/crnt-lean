import CRNT.Design.PositiveFactor

/-!
# A positive toric steady-state set missed by every pairwise round

The mass-action system ∅ → 2X, X → ∅, 2X → X with unit rates has field
2 - x - x². Its unique positive root is simple. Both closures stall at zero.
-/

namespace CRNT.Examples.RatioIncompleteness

open CRNT.RatioClosure

def y (i : Fin 3) : Complex (Fin 1) := fun _ => i.val

def N : Network (Fin 1) :=
  ⟨Fin 3, inferInstance, inferInstance, fun i => ⟨y i, ![y 2, y 0, y 1] i⟩⟩

def rates : N.RateConstants := ⟨fun _ => 1, fun _ => one_pos⟩

def K : Set (Fin 3 → ℝ) := {v | 2 * v 0 = v 1 + v 2}

theorem field (x : Concentration (Fin 1)) :
    N.IsMassActionSteadyState rates x ↔ 2 = x 0 + x 0 ^ 2 := by
  change (∀ s : Fin 1, ∑ i : Fin 3, (1 : ℝ) * (y i).massActionMonomial x *
    (((![y 2,y 0,y 1] i s : ℕ) : ℝ) - (y i s : ℝ)) = 0) ↔ _
  simp [Fin.sum_univ_succ, y, Complex.massActionMonomial]
  constructor <;> intro h <;> linarith

theorem raw (x : Concentration (Fin 1)) :
    N.IsMassActionSteadyState rates x ↔ Affine.monomials y x ∈ K := by
  rw [field]
  simp [K, Affine.monomials, y, Complex.massActionMonomial]

theorem unique_positive (x : Concentration (Fin 1)) (hx : x.Positive) :
    N.IsMassActionSteadyState rates x ↔ x 0 = 1 := by
  rw [field]
  constructor
  · intro h
    have he : (x 0 - 1) * (x 0 + 2) = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by linarith [hx 0]))
  · intro h
    norm_num [h]

theorem presentation : Presents y K N rates (fun _ => 1) := by
  refine ⟨fun _ => one_pos, (field _).mpr (by norm_num), fun x _ => ?_⟩
  rw [raw]
  simp [K, activity, Affine.monomials, Complex.massActionMonomial]

theorem robust : N.HasACRAt rates 0 ∧ N.HasToricSteadyStates rates := by
  refine ⟨⟨1, fun x hx => (unique_positive x hx).mp⟩,
    1, fun _ => y 1, fun _ => y 0, fun _ => 1, fun _ => one_pos, fun x hx => ?_⟩
  simp [unique_positive x hx, y, Complex.massActionMonomial]

private def witness : Fin 3 → ℝ := ![2,1,3]

private theorem mem : witness ∈ K := by
  change 2 * witness 0 = witness 1 + witness 2
  norm_num [witness]

private theorem inj : Function.Injective witness := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [witness] at h

private theorem distinct (i j : Fin 3) (h : gap y i j = 0) : i = j := by
  have he := congrFun h 0
  simp [gap, y, sub_eq_zero] at he
  exact Fin.ext he

/-- There are no pairwise equalities on the normalized kernel. -/
theorem stalled (n : ℕ) : stage y K n = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [stage, ih, step, bot_sup_eq]
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl,h⟩
    have he := inj (h witness mem (fun a b hab => congrArg witness
      (distinct a b (by simpa using hab))))
    simp [he, gap]

/-- With no reference, the all-ones vector forces any constant to be one.
The second kernel vector then separates every pair. -/
theorem affine_stalled (n : ℕ) : Affine.stage y K n = ⊥ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Affine.stage, ih, Affine.step, bot_sup_eq]
    apply le_bot_iff.mp
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,b,rfl,h⟩
    have hr (v : Fin 3 → ℝ) : Affine.Respects y ⊥ v := by
      intro a c d hd
      have he : Affine.equation (gap y a c) d = 0 := by simpa using hd
      have hz := congrFun he none
      simp [Affine.equation] at hz
      have hac := distinct a c (funext fun s => congrFun he (some s))
      simp [hz, hac]
    have hb : b = 0 := by
      apply Real.exp_injective
      rw [Real.exp_zero]
      simpa only [mul_one] using (h _ presentation.ones (hr _)).symm
    have hij : i = j := inj (by simpa [hb] using h witness mem (hr _))
    have he : Affine.equation (gap y i j) b = 0 := by
      funext k
      cases k <;> simp [Affine.equation, hb, hij, gap]
    simpa using he

noncomputable def seeded :=
  Affine.stage y K 0 ⊔ Submodule.span ℝ
    {Affine.equation (gap y 1 0) (Real.log 1)}

/-- Positive cancellation recovers the equation missed at every depth. -/
theorem seeded_valid : Affine.Valid y K seeded := by
  apply (Affine.valid_stage 0).factor (y 1) (y 0) one_pos (fun x => x 0 + 2)
  · intro x hx
    linarith [hx 0]
  intro x _ hk _
  have h := (field x).mp ((raw x).mpr hk)
  have he : (x 0 + 2) * (x 0 - 1) = 0 := by linarith
  simpa [y, Complex.massActionMonomial] using he

/-- The single new direction suffices for every affine log invariant. -/
theorem seeded_complete (d : Option (Fin 1) → ℝ) :
    d ∈ seeded ↔ ∀ x : Concentration (Fin 1), x.Positive →
      N.IsMassActionSteadyState rates x → Affine.point x ⬝ᵥ d = 0 := by
  simp only [raw]
  apply seeded_valid.complete
  · intro v hr
    have h₁ : Affine.equation (gap y 1 0) (Real.log 1) ∈ seeded :=
      (show Submodule.span ℝ _ ≤ seeded from le_sup_right)
        (Submodule.subset_span (Set.mem_singleton _))
    have h₂ : Affine.equation (gap y 2 0) (Real.log 1) ∈ seeded := by
      have he : Affine.equation (gap y 2 0) (Real.log 1) =
          Affine.equation (gap y 1 0) (Real.log 1) +
          Affine.equation (gap y 1 0) (Real.log 1) := by
        funext i
        cases i <;> norm_num [Affine.equation, gap, y]
      rw [he]
      exact seeded.add_mem h₁ h₁
    change 2 * v 0 = v 1 + v 2
    rw [hr _ _ _ h₁, hr _ _ _ h₂, Real.log_one, Real.exp_zero]
    ring
  · exact Affine.consistent_iff.mpr ⟨_, presentation.positive,
      seeded_valid _ presentation.positive ((raw _).mp presentation.steady)⟩

end CRNT.Examples.RatioIncompleteness
