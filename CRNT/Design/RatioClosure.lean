import CRNT.Design.ACRStandard
import CRNT.Equilibria.ToricSteadyStates
import CRNT.LinearAlgebra.OrthogonalComplement
import CRNT.Dynamics.MassActionAlgebra

/-!
# Iterated complex ratios on the positive orthant

Normalize each activity by its value at a fixed positive steady state. A fixed ratio
then becomes equality of two normalized coordinates. Intersecting the linear system
with these equalities implements *weighted* column merging. Taking the real span of
exponent differences implements saturation in log space. See docs/ratio-closure.md.
-/

namespace CRNT.RatioClosure

noncomputable section

variable {J S : Type} (y : J → Complex S) (K : Set (J → ℝ))

/-- Difference of exponents of two activities. -/
def gap (i j : J) : S → ℝ := (y i).toRealVector - (y j).toRealVector

/-- Equalities already implied by the known exponent differences. -/
def Respects (W : Submodule ℝ (S → ℝ)) (v : J → ℝ) : Prop :=
  ∀ i j, gap y i j ∈ W → v i = v j

/-- All two-coordinate consequences of the restricted system, closed under linear
combinations in exponent space. For mass action, K is a diagonally rescaled kernel. -/
def step (W : Submodule ℝ (S → ℝ)) : Submodule ℝ (S → ℝ) :=
  W ⊔ Submodule.span ℝ {d | ∃ i j, d = gap y i j ∧
    ∀ v ∈ K, Respects y W v → v i = v j}

/-- Starting from no assumptions, iterate the two inference rules. -/
def stage : ℕ → Submodule ℝ (S → ℝ)
  | 0 => ⊥
  | n + 1 => step y K (stage n)

theorem infer_gap {W : Submodule ℝ (S → ℝ)} {i j : J}
    (h : ∀ v ∈ K, Respects y W v → v i = v j) :
    gap y i j ∈ step y K W :=
  (show Submodule.span ℝ _ ≤ step y K W from le_sup_right)
    (Submodule.subset_span ⟨i, j, rfl, h⟩)

theorem step_mono : Monotone (step y K) := by
  intro W U h
  refine sup_le_sup h (Submodule.span_mono ?_)
  rintro d ⟨i, j, rfl, hij⟩
  exact ⟨i, j, rfl, fun v hv he => hij v hv (fun a b hab => he a b (h hab))⟩

theorem stage_mono : Monotone (stage y K) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

/-- Each productive round adds at least one independent exponent difference. -/
theorem stabilized [Fintype S] :
    step y K (stage y K (Fintype.card S)) = stage y K (Fintype.card S) := by
  have aux (n : ℕ) : step y K (stage y K n) = stage y K n ∨
      n ≤ Module.finrank ℝ (stage y K n) := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      rcases ih with h | h
      · left
        rw [stage, h, h]
      by_cases he : step y K (stage y K n) = stage y K n
      · left
        rw [stage, he, he]
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt h
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left (Ne.symm he)))))
  rcases aux (Fintype.card S) with h | h
  · exact h
  symm
  apply Submodule.eq_of_le_of_finrank_le le_sup_left
  exact (Submodule.finrank_le _).trans ((Module.finrank_pi ℝ).le.trans h)

/-- The bound yields the least closed space, independent of redundant rounds. -/
theorem least {W : Submodule ℝ (S → ℝ)} (h : step y K W ≤ W) (n : ℕ) :
    stage y K n ≤ W := by
  induction n with
  | zero => exact bot_le
  | succ n ih => exact (step_mono y K ih).trans h

/-- Free coordinates of one member of a spanning family agree after normalization.
Other coordinates of the family can overlap arbitrarily (Prop. 4.12, ratio direction).
The all-ones vector belongs to the normalized kernel at a reference solution. -/
theorem free_pair {I : Type} [Fintype I] (b : I → J → ℝ)
    (hK : K ⊆ Submodule.span ℝ (Set.range b)) (hone : (fun _ => 1) ∈ K)
    (k : I) (i j : J) (hfree : ∀ l, l ≠ k → b l i = 0 ∧ b l j = 0) :
    gap y i j ∈ stage y K 1 := by
  classical
  have eval (v : J → ℝ) (hv : v ∈ K) : ∃ c : ℝ, v i = c * b k i ∧ v j = c * b k j := by
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hK hv)
    refine ⟨c k, ?_, ?_⟩
    · rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rfl
      · intro l _ hl
        simp [(hfree l hl).1]
      · simp
    · rw [Finset.sum_apply, Finset.sum_eq_single k]
      · rfl
      · intro l _ hl
        simp [(hfree l hl).2]
      · simp
  obtain ⟨a, ha, ha'⟩ := eval _ hone
  have hne : a ≠ 0 := by intro h; simp [h] at ha
  have he := mul_left_cancel₀ hne (ha.symm.trans ha')
  apply infer_gap
  intro v hv _
  obtain ⟨c, h, h'⟩ := eval v hv
  rw [h, h', he]

/-- The two-round mechanism of Remark 3.5 and §5.1. A translated pair inherits
the first ratio. A third coordinate can then join it by a residual equation. -/
theorem collapse {a b i j k : J} (hfirst : ∀ v ∈ K, v a = v b)
    (hshift : gap y i j = gap y a b)
    (hrow : ∀ v ∈ K, v i = v j → v i = v k) :
    gap y i k ∈ stage y K 2 := by
  have h : gap y i j ∈ stage y K 1 := by
    rw [hshift]
    exact infer_gap y K (fun v hv _ => hfirst v hv)
  exact infer_gap y K (fun v hv he => hrow v hv (he i j h))

variable [Fintype S]

/-- A separating witness for the first round. A function of a kernel vector
can assign labels to the exponents. Their differences must vanish on every
first-round generator, hence on its entire span. -/
theorem separate_first (hy : ∀ i j, y i = y j → i = j) (v : J → ℝ) (hv : v ∈ K)
    (w : S → ℝ) (f : ℝ → ℝ) (hf : ∀ i, ∑ s, w s * (y i s : ℝ) = f (v i)) :
    w ∈ orthSum (stage y K 1) := by
  have hr : Respects y ⊥ v := by
    intro i j h
    have he : gap y i j = 0 := by simpa using h
    have eq := sub_eq_zero.mp (show (y i).toRealVector - (y j).toRealVector = 0 from he)
    apply congrArg v
    apply hy
    funext s
    simpa using congrFun eq s
  rw [stage, stage, step, bot_sup_eq]
  apply mem_orthSum_span
  rintro _ ⟨i,j,rfl,h⟩
  simp only [gap, Pi.sub_apply, Complex.toRealVector_apply, mul_sub,
    Finset.sum_sub_distrib, hf, h v hv hr, sub_self]

/-- Normalized monomial coordinates. -/
def activity (x₀ x : Concentration S) (i : J) : ℝ :=
  (y i).massActionMonomial x / (y i).massActionMonomial x₀

variable {x₀ x : Concentration S}

theorem activity_eq_iff (h₀ : x₀.Positive) (hx : x.Positive) (i j : J) :
    activity y x₀ x i = activity y x₀ x j ↔
    ∑ s, (Real.log (x s) - Real.log (x₀ s)) * gap y i j s = 0 := by
  have hp := Complex.massActionMonomial_pos hx
  have hq := Complex.massActionMonomial_pos h₀
  have pos (k : J) : 0 < activity y x₀ x k := div_pos (hp _) (hq _)
  rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr (pos i)) (Set.mem_Ioi.mpr (pos j))]
  unfold activity
  rw [Real.log_div (hp _).ne' (hq _).ne', Real.log_div (hp _).ne' (hq _).ne',
    log_massActionMonomial hx, log_massActionMonomial hx,
    log_massActionMonomial h₀, log_massActionMonomial h₀]
  simp only [gap, Pi.sub_apply, Complex.toRealVector_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib, mul_comm]
  constructor <;> intro h <;> linarith

/-- Soundness at every depth, including the fixed point. -/
theorem sound (h₀ : x₀.Positive) (hx : x.Positive) (hv : activity y x₀ x ∈ K) (n : ℕ) :
    (fun s => Real.log (x s) - Real.log (x₀ s)) ∈ orthSum (stage y K n) := by
  induction n with
  | zero => simp [stage, mem_orthSum]
  | succ n ih =>
    have he : Respects y (stage y K n) (activity y x₀ x) :=
      fun i j hij => (activity_eq_iff y h₀ hx i j).mpr (mem_orthSum.mp ih _ hij)
    rw [stage, step, mem_orthSum]
    intro d hd
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hd
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mem_orthSum.mp ih u hu, zero_add]
    refine mem_orthSum.mp (mem_orthSum_span ?_) w hw
    rintro _ ⟨i, j, rfl, hij⟩
    exact (activity_eq_iff y h₀ hx i j).mp (hij _ hv he)

theorem respects_stage (h₀ : x₀.Positive) (hx : x.Positive)
    (hv : activity y x₀ x ∈ K) (n : ℕ) : Respects y (stage y K n) (activity y x₀ x) :=
  fun i j hij => (activity_eq_iff y h₀ hx i j).mpr
    (mem_orthSum.mp (sound y K h₀ hx hv n) _ hij)

variable [DecidableEq S] {N : Network S} {κ : N.RateConstants}

/-- A reference solution and an exact presentation of positive steady states.
One may eliminate redundant rows or coordinates before applying the closure. -/
structure Presents (N : Network S) (κ : N.RateConstants) (x₀ : Concentration S) : Prop where
  positive : x₀.Positive
  steady : N.IsMassActionSteadyState κ x₀
  iff_mem : ∀ x : Concentration S, x.Positive →
    (N.IsMassActionSteadyState κ x ↔ activity y x₀ x ∈ K)

/-- Column scaling by the reference monomials. Product-only columns of this full
complex matrix are zero. They may also be omitted in a custom presentation. -/
def normalizedKernel (N : Network S) (κ : N.RateConstants) (x₀ : Concentration S) :
    Set (N.ComplexIdx → ℝ) :=
  {v | N.complexMap (N.kineticMap κ (fun i => N.complexMonomialVector x₀ i * v i)) = 0}

theorem canonical (h₀ : x₀.Positive) (hs : N.IsMassActionSteadyState κ x₀) :
    Presents (fun i : N.ComplexIdx => i.val) (normalizedKernel N κ x₀) N κ x₀ := by
  refine ⟨h₀, hs, fun x _ => ?_⟩
  have eq : (fun i => N.complexMonomialVector x₀ i *
      activity (fun i : N.ComplexIdx => i.val) x₀ x i) = N.complexMonomialVector x := by
    funext i
    exact mul_div_cancel₀ _ (Complex.massActionMonomial_pos h₀ i.val).ne'
  simp only [normalizedKernel, Set.mem_ofPred_eq, eq, ← N.massActionVectorField_eq]
  exact ⟨fun h => funext h, fun h s => congrFun h s⟩

variable {y K} (P : Presents y K N κ x₀)

include P in
theorem Presents.ones : (fun _ => 1) ∈ K := by
  have h := (P.iff_mem _ P.positive).mp P.steady
  have he : activity y x₀ x₀ = fun _ => 1 := by
    funext i
    exact div_self (Complex.massActionMonomial_pos P.positive _).ne'
  exact he ▸ h

include P in
theorem Presents.acr {n : ℕ} {s : S} (h : Pi.single s (1 : ℝ) ∈ stage y K n) :
    N.HasACRAt κ s := by
  refine ⟨x₀ s, fun x hx hs => ?_⟩
  have hz := mem_orthSum.mp (sound y K P.positive hx ((P.iff_mem x hx).mp hs) n) _ h
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (hx s)) (Set.mem_Ioi.mpr (P.positive s))
  simpa [Pi.single_apply, sub_eq_zero] using hz

include P in
/-- Concentration ratio robustness, with its positive value exhibited. -/
theorem Presents.crr {n : ℕ} {s t : S}
    (h : Pi.single s (1 : ℝ) - Pi.single t 1 ∈ stage y K n)
    (hx : x.Positive) (hs : N.IsMassActionSteadyState κ x) :
    x s / x t = x₀ s / x₀ t := by
  have hz := mem_orthSum.mp (sound y K P.positive hx ((P.iff_mem x hx).mp hs) n) _ h
  simp [Pi.single_apply, mul_sub, Finset.sum_sub_distrib] at hz
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (div_pos (hx s) (hx t)))
    (Set.mem_Ioi.mpr (div_pos (P.positive s) (P.positive t)))
  rw [Real.log_div (hx s).ne' (hx t).ne', Real.log_div (P.positive s).ne' (P.positive t).ne']
  linarith

include P in
/-- If enforcing the discovered ratios annihilates every residual row, they are
also sufficient. This is positive-locus toricity, without a claim about ideals. -/
theorem Presents.toric [Fintype J] {n : ℕ}
    (h : ∀ v, Respects y (stage y K n) v → v ∈ K) : N.HasToricSteadyStates κ := by
  classical
  let I := {p : J × J // gap y p.1 p.2 ∈ stage y K n}
  let e := Fintype.equivFin I
  let c (p : I) := (y p.val.1).massActionMonomial x₀ / (y p.val.2).massActionMonomial x₀
  have hp := Complex.massActionMonomial_pos P.positive
  refine ⟨Fintype.card I, fun k => y (e.symm k).val.1, fun k => y (e.symm k).val.2,
    fun k => c (e.symm k), fun k => div_pos (hp _) (hp _), fun x hx => ?_⟩
  have iff_pair (p : I) : (y p.val.1).massActionMonomial x =
      c p * (y p.val.2).massActionMonomial x ↔
      activity y x₀ x p.val.1 = activity y x₀ x p.val.2 := by
    unfold c activity
    rw [div_mul_eq_mul_div, eq_div_iff (hp _).ne', div_eq_div_iff (hp _).ne' (hp _).ne', mul_comm
      ((y p.val.1).massActionMonomial x₀)]
  rw [P.iff_mem x hx]
  constructor
  · exact fun hv k => (iff_pair _).mpr
      (respects_stage y K P.positive hx hv n _ _ (e.symm k).property)
  · intro hr
    apply h
    intro i j hij
    let p : I := ⟨(i, j), hij⟩
    exact (iff_pair p).mp (by simpa only [Equiv.symm_apply_apply] using hr (e p))

end

end CRNT.RatioClosure
