import CRNT.Design.RealRatioCertificate

/-!
# Exhaustive grid criterion for real polynomial implications

No real Nullstellensatz is needed here. A fixed box has a finite certificate
when it contains no zero. Global validity quantifies over all integer radii.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial Metric
noncomputable section

variable {U : Type} [Fintype U]

/-- Simultaneous value and Lipschitz bound, with a syntax-directed proof. -/
inductive Bound (n : ℕ) : MvPolynomial U ℝ → ℝ → Prop
  | const (a : ℝ) : Bound n (C a) |a|
  | add {p q A B} : Bound n p A → Bound n q B → Bound n (p + q) (A + B)
  | mulX {p A} (i : U) : Bound n p A → Bound n (p * X i) (A * (n + 1 : ℝ))

omit [Fintype U] in
theorem exists_bound (n : ℕ) (p : MvPolynomial U ℝ) : ∃ A, Bound n p A := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_, .const a⟩
  | add _ _ h g => exact ⟨_, .add h.choose_spec g.choose_spec⟩
  | mul_X _ i h => exact ⟨_, .mulX i h.choose_spec⟩

theorem Bound.spec {n : ℕ} {p : MvPolynomial U ℝ} {A : ℝ} (h : Bound n p A)
    (x y : U → ℝ) (hx : ‖x‖ ≤ n) (hy : ‖y‖ ≤ n) :
    |eval x p| ≤ A ∧ |eval x p - eval y p| ≤ A * ‖x - y‖ := by
  induction h with
  | const a => simp [mul_nonneg (abs_nonneg a) (norm_nonneg (x-y))]
  | add h g ih ig =>
    rw [map_add, map_add]
    refine ⟨(abs_add_le _ _).trans (add_le_add ih.1 ig.1), ?_⟩
    rw [add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans (add_le_add ih.2 ig.2)
  | @mulX p A i h ih =>
    have hn := le_trans (abs_nonneg _) ih.1
    have hi : |x i| ≤ n := (norm_le_pi_norm x i).trans hx
    have hj : |y i| ≤ n := (norm_le_pi_norm y i).trans hy
    have hd : |x i - y i| ≤ ‖x - y‖ := norm_le_pi_norm (x-y) i
    simp only [map_mul, eval_X]
    constructor
    · rw [abs_mul]
      exact mul_le_mul ih.1 (by linarith : |x i| ≤ (n : ℝ) + 1) (abs_nonneg _) hn
    rw [show eval x p * x i - eval y p * y i =
      eval x p * (x i - y i) + (eval x p - eval y p) * y i by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul]
    exact (add_le_add (mul_le_mul ih.1 hd (abs_nonneg _) hn)
      (mul_le_mul ih.2 hj (abs_nonneg _) (mul_nonneg hn (norm_nonneg _)))).trans (by
        apply le_of_eq; ring)

def grid (n k : ℕ) (j : U → Fin (2*n*k+1)) : U → ℝ :=
  fun i => (j i).val / (k : ℝ) - n

theorem grid_mem (n k : ℕ) (hk : 0 < k) (j : U → Fin (2*n*k+1)) :
    ‖grid n k j‖ ≤ n := by
  apply (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).mpr
  intro i
  have hm : ((j i).val : ℝ) ≤ 2 * n * k := by exact_mod_cast Nat.le_of_lt_succ (j i).isLt
  rw [Real.norm_eq_abs, abs_le]
  unfold grid
  constructor
  · linarith [show 0 ≤ ((j i).val : ℝ) / k by positivity]
  · have := (div_le_iff₀ (by positivity : (0 : ℝ) < k)).mpr hm
    linarith

theorem grid_dense (n k : ℕ) (hk : 0 < k) (x : U → ℝ) (hx : ‖x‖ ≤ n) :
    ∃ j, ‖grid n k j - x‖ ≤ 1 / (k : ℝ) := by
  have hb (i : U) : -(n : ℝ) ≤ x i ∧ x i ≤ n :=
    abs_le.mp ((norm_le_pi_norm x i).trans hx)
  let t (i : U) := (x i + n) * k
  have hl (i : U) : 0 ≤ t i := mul_nonneg (by linarith [(hb i).1]) (by positivity)
  have hu (i : U) : ⌊t i⌋₊ ≤ 2*n*k := by
    rw [← Nat.floor_natCast (R := ℝ) (2*n*k)]
    apply Nat.floor_mono
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(hb i).2]) (by positivity)
  refine ⟨fun i => ⟨_,Nat.lt_succ_of_le (hu i)⟩, ?_⟩
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))).mpr
  intro i
  rw [Real.norm_eq_abs, abs_le]
  change -(1 / (k : ℝ)) ≤ (⌊t i⌋₊ : ℝ) / k - n - x i ∧
    (⌊t i⌋₊ : ℝ) / k - n - x i ≤ 1 / k
  have hk' : (0 : ℝ) < k := by positivity
  have h₁ := Nat.floor_le (hl i)
  have h₂ := Nat.lt_floor_add_one (t i)
  generalize ⌊t i⌋₊ = v at h₁ h₂ ⊢
  unfold t at h₁ h₂
  constructor <;> field_simp <;> linarith

/-- Only finitely many sample points at a given radius and resolution. -/
def GridCheck (p : MvPolynomial U ℝ) (n : ℕ) :=
  ∃ A, Bound n p A ∧ ∃ k : ℕ, 0 < k ∧
    ∀ j, A / k < |eval (grid n k j) p|

theorem grid_iff (p : MvPolynomial U ℝ) (n : ℕ) :
    GridCheck p n ↔ ∀ x : U → ℝ, ‖x‖ ≤ n → eval x p ≠ 0 := by
  constructor
  · rintro ⟨A,h,k,hk,hg⟩ x hx he
    obtain ⟨j,hj⟩ := grid_dense n k hk x hx
    obtain ⟨ha,hd⟩ := h.spec _ _ (grid_mem n k hk j) hx
    rw [he, sub_zero] at hd
    apply (hg j).not_ge
    exact (hd.trans (mul_le_mul_of_nonneg_left hj ((abs_nonneg _).trans ha))).trans
      (by rw [← mul_div_assoc, mul_one])
  intro h
  obtain ⟨A,ha⟩ := exists_bound n p
  have hcont : Continuous (fun x : U → ℝ => |eval x p|) := by
    apply Continuous.abs
    clear h ha
    induction p using MvPolynomial.induction_on with
    | C => simp [continuous_const]
    | add _ _ h g => simp only [map_add]; exact h.add g
    | mul_X _ i h => simp only [map_mul, eval_X]; exact h.mul (continuous_apply i)
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (0 : U → ℝ) (n : ℝ)).exists_isMinOn
    ⟨0,mem_closedBall_self (by positivity)⟩ hcont.continuousOn
  have hp := abs_pos.mpr (h x (by simpa using hx))
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (A / |eval x p|))
  have hk' := lt_of_le_of_lt (le_max_left _ _) hk
  refine ⟨A,ha,k,by exact_mod_cast hk',fun j => ?_⟩
  have he := (div_lt_iff₀ hp).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  apply lt_of_lt_of_le ((div_lt_iff₀ hk').mpr (by rw [mul_comm]; exact he))
  exact hmin (by simpa using grid_mem n k (by exact_mod_cast hk') j)

/-- Its zeros encode a common zero of F at which p does not vanish. -/
def violation {I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ) :
    MvPolynomial (Option U) ℝ :=
  (X none * rename some p - 1) ^ 2 + ∑ i, (rename some (F i)) ^ 2

theorem exhaustive {I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ) :
    (∀ n, GridCheck (violation F p) n) ↔
    ∀ x : U → ℝ, (∀ i, eval x (F i) = 0) → eval x p = 0 := by
  simp only [grid_iff, violation, map_add, map_pow, map_sub, map_mul, eval_X,
    eval_rename, map_one, map_sum]
  constructor
  · intro h x hx
    by_contra hn
    let z : Option U → ℝ := fun i => i.elim (eval x p)⁻¹ x
    obtain ⟨n,hn'⟩ := exists_nat_gt ‖z‖
    apply h n z hn'.le
    rw [show z ∘ some = x from rfl, show z none = (eval x p)⁻¹ from rfl]
    simp [hx, hn]
  intro h n z _ he
  have hz : ∀ i, eval (z ∘ some) (F i) = 0 := by
    intro i
    have hi := Finset.single_le_sum (f := fun j => eval (z ∘ some) (F j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_nonneg (z none * eval (z ∘ some) p - 1)]
  rw [h _ hz] at he
  norm_num [hz] at he

variable {S : Type} [Fintype S] [DecidableEq S] (N : Network S) (κ : N.RateConstants)

/-- Complete for a specified monomial ratio. Each radius has a finite check.
The quantifier over radii is essential to this proof. -/
theorem grid_complete (a b : Complex S) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      (Feasible N κ ∧ ∀ n, GridCheck
        (violation (liftSystem (balances N κ)) (rename Sum.inl (cross a b))) n) := by
  rw [exhaustive, cross_iff]
  exact Affine.pinned_iff_no_counterexample N κ a b

/-- Feasibility itself is decided semantically by the same grid criterion. -/
theorem grid_infeasible :
    ¬ Feasible N κ ↔ ∀ n, GridCheck
      (violation (liftSystem (N.steadyStatePolynomial κ)) (rename Sum.inl 1)) n := by
  rw [exhaustive, ← lift_iff]
  constructor
  · intro hn x hx hf
    exact (hn ⟨x,hx,fun i => by rw [← N.eval_steadyStatePolynomial]; exact hf i⟩).elim
  rintro h ⟨x,hx,hs⟩
  have he := h x hx (fun i => by rw [N.eval_steadyStatePolynomial]; exact hs i)
  exact one_ne_zero (by simpa only [map_one] using he)

/-- Eliminate even the existential concentration from the criterion. -/
theorem reference_free (a b : Complex S) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      ((∃ n, ¬ GridCheck
        (violation (liftSystem (N.steadyStatePolynomial κ)) (rename Sum.inl 1)) n) ∧
       ∀ n, GridCheck
        (violation (liftSystem (balances N κ)) (rename Sum.inl (cross a b))) n) := by
  rw [grid_complete, ← not_forall, ← grid_infeasible, not_not]

end
end CRNT.RatioClosure.RealCertificate
