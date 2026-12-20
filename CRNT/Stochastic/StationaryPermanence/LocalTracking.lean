import CRNT.Stochastic.StationaryPermanence.AnchoredLaw

/-!
# Finite-box uniformized local tracking along a finite ODE arc

Milestone 4 (Part 1) of `docs/stochastic-permanence-plan.md`. Proves that for **any** finite
chemical reaction network `N` (no conservativity, no weak reversibility, no non-explosion, and no
moment assumption on `p`), any CME-stationary nonnegative function `p`, and any ODE solution
`γ : [0, T] → [0, R_box]^S`:

If a count `n₀` starts close to `γ 0`, then at volume `V → ∞` the mass of `p` inside any fixed
Euclidean ball around `γ T` is at least `p n₀ / 2`.

The proof works purely at the discrete finite-box level:
1. Uniformize the generator on the finite count box `Box(V) = {n | ∀ q, n q ≤ ⌈(R_box + 2) V⌉₊}`
   with rate `Λ = Λ₀ V`, killing exits.
2. CME stationarity gives sub-invariance `∑_{n ∈ Box} p(n) P_V(n, m) ≤ p(m)` on `Box(V)` without
   any moment or non-explosion hypothesis.
3. Propagating the tube-killed sub-distribution `μ_j` for `K = ⌊T Λ⌋₊` steps and freezing the
   squared tracking error upon tube exit yields the elementary recurrence
   `E_{j+1} ≤ (1 + C_lip / V) E_j + C_var / V²`, forcing exit probability `≤ 1 / 2` and hence
   `p(n₀) / 2 ≤ ∑_{m ∈ Ball(γ T, r)} p(m)` for large `V`.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Elementary linear recurrence bound: if `E (j+1) ≤ (1 + α) * E j + β` with `0 ≤ α, β` and
`0 ≤ E 0`, then `E j ≤ exp (α * j) * (E 0 + j * β)`. -/
private theorem linear_recurrence_le_exp {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (E : ℕ → ℝ) (hE0 : 0 ≤ E 0) (hstep : ∀ j, E (j + 1) ≤ (1 + α) * E j + β) :
    ∀ j : ℕ, E j ≤ Real.exp (α * (j : ℝ)) * (E 0 + (j : ℝ) * β) := by
  intro j
  have h1 : ∀ k : ℕ, E k ≤ (1 + α) ^ k * (E 0 + (k : ℝ) * β) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        have h1α : 1 ≤ 1 + α := by linarith
        have hpow_ge1 : 1 ≤ (1 + α) ^ k := one_le_pow₀ h1α
        have hpow_nn : 0 ≤ (1 + α) ^ k := by positivity
        calc E (k + 1)
            ≤ (1 + α) * E k + β := hstep k
          _ ≤ (1 + α) * ((1 + α) ^ k * (E 0 + (k : ℝ) * β)) + β := by
              have hmul := mul_le_mul_of_nonneg_left ih (by linarith : 0 ≤ 1 + α)
              linarith
          _ = (1 + α) ^ (k + 1) * (E 0 + (k : ℝ) * β) + β := by rw [pow_succ']; ring
          _ ≤ (1 + α) ^ (k + 1) * (E 0 + (k : ℝ) * β) + (1 + α) ^ (k + 1) * β := by
              have hpow1 : 1 ≤ (1 + α) ^ (k + 1) := one_le_pow₀ h1α
              nlinarith
          _ = (1 + α) ^ (k + 1) * (E 0 + ((k + 1 : ℕ) : ℝ) * β) := by push_cast; ring
  refine (h1 j).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  calc (1 + α) ^ j
      ≤ (Real.exp α) ^ j := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp α]) j
    _ = Real.exp (α * (j : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- Mean value bound on `[a, b]` for real functions with bounded derivative. -/
private theorem mvt_abs_le {f f' : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hd : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hb : ∀ t ∈ Set.Icc a b, |f' t| ≤ C) :
    |f b - f a| ≤ C * (b - a) := by
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hd t ht).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t ht)
    (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using hmvt

/-- Coordinatewise MVT bound for a differentiable ODE solution `γ` on `[a, b]` with bounded
Lipschitz vector field `F`: `|γ b q - γ a q - (b - a) * F(γ a) q| ≤ (b - a)^2 * L_F * M_F`. -/
private theorem ode_euler_error (N : Network S) (κ : N.RateConstants)
    {γ : ℝ → Concentration S} {a b M_F L_F : ℝ} (hab : a ≤ b) (hMF : 0 ≤ M_F) (hLF : 0 ≤ L_F)
    (hγd : ∀ t ∈ Set.Icc a b, HasDerivAt γ (N.massActionVectorField κ (γ t)) t)
    (hF_bdd : ∀ t ∈ Set.Icc a b, ∀ q : S, |N.massActionVectorField κ (γ t) q| ≤ M_F)
    (hF_lip : ∀ t ∈ Set.Icc a b, ∀ q : S,
      |N.massActionVectorField κ (γ t) q - N.massActionVectorField κ (γ a) q| ≤
        L_F * ∑ s : S, |γ t s - γ a s|) :
    ∀ q : S, |γ b q - γ a q - (b - a) * N.massActionVectorField κ (γ a) q| ≤
      (b - a) ^ 2 * (L_F * (Fintype.card S : ℝ) * M_F) := by
  have hdisp : ∀ t ∈ Set.Icc a b, ∀ s : S, |γ t s - γ a s| ≤ M_F * (t - a) := fun t ht s =>
    mvt_abs_le ht.1 (fun τ hτ => (hasDerivAt_pi.mp (hγd τ ⟨hτ.1, hτ.2.trans ht.2⟩)) s)
      (fun τ hτ => hF_bdd τ ⟨hτ.1, hτ.2.trans ht.2⟩ s)
  intro q
  let g : ℝ → ℝ := fun τ => γ τ q - (τ - a) * N.massActionVectorField κ (γ a) q
  have hgd : ∀ τ ∈ Set.Icc a b,
      HasDerivAt g (N.massActionVectorField κ (γ τ) q - N.massActionVectorField κ (γ a) q) τ := by
    intro τ hτ
    have h1 := (hasDerivAt_pi.mp (hγd τ hτ)) q
    have h2 : HasDerivAt (fun x => (x - a) * N.massActionVectorField κ (γ a) q)
        (N.massActionVectorField κ (γ a) q) τ := by
      simpa using ((hasDerivAt_id τ).sub_const a).mul_const (N.massActionVectorField κ (γ a) q)
    exact h1.sub h2
  have hg_bd : ∀ τ ∈ Set.Icc a b,
      |N.massActionVectorField κ (γ τ) q - N.massActionVectorField κ (γ a) q| ≤
        (b - a) * (L_F * (Fintype.card S : ℝ) * M_F) := by
    intro τ hτ
    calc |N.massActionVectorField κ (γ τ) q - N.massActionVectorField κ (γ a) q|
        ≤ L_F * ∑ s : S, |γ τ s - γ a s| := hF_lip τ hτ q
      _ ≤ L_F * ∑ _s : S, M_F * (τ - a) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hdisp τ hτ s) hLF
      _ = L_F * ((Fintype.card S : ℝ) * (M_F * (τ - a))) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ L_F * ((Fintype.card S : ℝ) * (M_F * (b - a))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hMF) (Nat.cast_nonneg _)) hLF
      _ = (b - a) * (L_F * (Fintype.card S : ℝ) * M_F) := by ring
  have hmvt := mvt_abs_le hab hgd hg_bd
  have hga : g b - g a = γ b q - γ a q - (b - a) * N.massActionVectorField κ (γ a) q := by
    dsimp [g]; ring
  rw [hga] at hmvt
  calc |γ b q - γ a q - (b - a) * N.massActionVectorField κ (γ a) q|
      ≤ (b - a) * (L_F * (Fintype.card S : ℝ) * M_F) * (b - a) := hmvt
    _ = (b - a) ^ 2 * (L_F * (Fintype.card S : ℝ) * M_F) := by ring

set_option maxHeartbeats 1600000 in
/-- **Finite-box uniformized local tracking.**
For any network `N`, positive rates `κ`, ODE solution `γ : [0, T] → [0, R_box]^S`, and target
radius `r_ball > 0`, there exist `δ_init > 0` and `V₀ ≥ 1` such that for all `V ≥ V₀`, every
CME-stationary nonnegative `p` at volume `V`, and every count `n₀` with
`∑ q, (n₀ q / V - γ 0 q)^2 ≤ δ_init^2`, we have:
`p n₀ / 2 ≤ ∑' m, if ∑ q, (m q / V - γ T q)^2 < r_ball^2 then p m else 0`. -/
theorem uniformized_local_tracking (N : Network S) (κ : N.RateConstants)
    {T R_box r_ball : ℝ} (hT : 0 ≤ T) (hR_box : 1 ≤ R_box) (hr_ball : 0 < r_ball)
    (γ : ℝ → Concentration S)
    (hγd : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (N.massActionVectorField κ (γ t)) t)
    (hγ_box : ∀ t ∈ Set.Icc 0 T, ∀ q : S, 0 ≤ γ t q ∧ γ t q ≤ R_box) :
    ∃ (δ_init V₀ : ℝ), 0 < δ_init ∧ 1 ≤ V₀ ∧
      ∀ (V : ℝ) (hV : 0 < V), V₀ ≤ V →
        ∀ (p : (S → ℕ) → ℝ), (∀ n, 0 ≤ p n) → HasSum p 1 →
          N.IsCMEStationary (N.volumeScale κ V hV) p →
          ∀ (n₀ : S → ℕ),
            ∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2 ≤ δ_init ^ 2 →
            p n₀ / 2 ≤
              ∑' m, if ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 < r_ball ^ 2 then p m else 0 := by
  classical
  -- 1. Tube radius `r_tube = min (1 / 2) (r_ball / 2)` and enlarged box `R_big = R_box + 2`
  set r_tube : ℝ := min (1 / 2) (r_ball / 2) with hr_tube_def
  have hr_tube_pos : 0 < r_tube := lt_min (by norm_num) (by positivity)
  have hr_tube_le_half : r_tube ≤ 1 / 2 := min_le_left _ _
  have hr_tube_le_rb : r_tube ≤ r_ball / 2 := min_le_right _ _
  set R_big : ℝ := R_box + 2 with hR_big_def
  set R_eval : ℝ := R_big + 1 with hR_eval_def
  have hR_eval_nn : 0 ≤ R_eval := by linarith
  set d : ℕ := Fintype.card S with hd_def
  -- Uniform stoichiometry bound `M_step`
  set M_step : ℕ := 1 + ∑ r : N.R, ∑ q : S, ((N.reaction r).source q + (N.reaction r).target q)
    with hM_step_def
  have hstep_le : ∀ r q, |N.reactionVector r q| ≤ (M_step : ℝ) := fun r q => by
    have h1 : (N.reaction r).source q + (N.reaction r).target q ≤
        ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') :=
      Finset.single_le_sum (f := fun q' => (N.reaction r).source q' + (N.reaction r).target q')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have h2 : ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') ≤
        ∑ r' : N.R, ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q') :=
      Finset.single_le_sum
        (f := fun r' => ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    have hs : ((N.reaction r).source q : ℝ) ≤ M_step := by exact_mod_cast (by omega : (N.reaction r).source q ≤ M_step)
    have ht : ((N.reaction r).target q : ℝ) ≤ M_step := by exact_mod_cast (by omega : (N.reaction r).target q ≤ M_step)
    simp only [reactionVector, Reaction.vector]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((N.reaction r).source q),
      Nat.cast_nonneg (α := ℝ) ((N.reaction r).target q)]
  -- 2. Uniformization rate constant `Λ₀`, rate error, jump variance, and Lipschitz bound on `[0, R_eval]^S`
  let R_rate : N.R → ℝ := fun r =>
    κ.k r * ((R_eval + N.srcMol r + 1) ^ N.srcMol r) ^ d
  let R_err : N.R → ℝ := fun r =>
    κ.k r * (((R_eval + N.srcMol r + 1) ^ N.srcMol r) ^ (d + 1) *
      ((d : ℝ) * (N.srcMol r : ℝ) ^ 2))
  set Λ₀ : ℝ := 1 + ∑ r : N.R, R_rate r with hΛ₀_def
  have hΛ₀_ge1 : 1 ≤ Λ₀ := by
    have : 0 ≤ ∑ r : N.R, R_rate r :=
      Finset.sum_nonneg fun r _ => mul_nonneg (κ.positive r).le (by positivity)
    linarith
  have hΛ₀_pos : 0 < Λ₀ := by linarith
  set C_rate_err : ℝ := ∑ r : N.R, R_err r * (M_step : ℝ) with hC_rate_err_def
  have hC_rate_err_nn : 0 ≤ C_rate_err :=
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (κ.positive r).le (by positivity))
      (Nat.cast_nonneg _)
  set C_jump : ℝ := ∑ r : N.R, R_rate r * ∑ q : S, (N.reactionVector r q) ^ 2 with hC_jump_def
  have hC_jump_nn : 0 ≤ C_jump :=
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (κ.positive r).le (by positivity))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  set M_F : ℝ := (∑ r : N.R, R_rate r) * (M_step : ℝ) with hM_F_def
  have hM_F_nn : 0 ≤ M_F := mul_nonneg
    (Finset.sum_nonneg fun r _ => mul_nonneg (κ.positive r).le (by positivity)) (Nat.cast_nonneg _)
  -- Lipschitz constant `L_F` of `F_κ` on `[0, R_eval]^S`
  obtain ⟨L_nn, hL_lip⟩ := ((N.contDiff_massActionVectorField κ).contDiffOn
    (s := Set.Icc (0 : Concentration S) (fun _ => R_eval))).exists_lipschitzOnWith
    (by simp) (convex_Icc _ _) isCompact_Icc
  set L_F : ℝ := (L_nn : ℝ) with hL_F_def
  have hL_F_nn : 0 ≤ L_F := NNReal.coe_nonneg L_nn
  have hF_lip_coord : ∀ x y : Concentration S,
      x ∈ Set.Icc (0 : Concentration S) (fun _ => R_eval) →
      y ∈ Set.Icc (0 : Concentration S) (fun _ => R_eval) →
      ∀ q : S, |N.massActionVectorField κ x q - N.massActionVectorField κ y q| ≤
        L_F * ∑ s : S, |x s - y s| := by
    intro x y hx hy q
    have h1 := hL_lip.dist_le_mul x hx y hy
    have hq_le : |N.massActionVectorField κ x q - N.massActionVectorField κ y q| ≤
        dist (N.massActionVectorField κ x) (N.massActionVectorField κ y) := by
      rw [← Real.dist_eq]; exact dist_le_pi_dist _ _ q
    have hxy_le : dist x y ≤ ∑ s : S, |x s - y s| := by
      rw [dist_pi_le_iff (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
      intro s; rw [Real.dist_eq]
      exact Finset.single_le_sum (f := fun s' => |x s' - y s'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ s)
    exact le_trans hq_le (le_trans h1 (mul_le_mul_of_nonneg_left hxy_le hL_F_nn))
  have hF_bdd_box : ∀ x : Concentration S,
      x ∈ Set.Icc (0 : Concentration S) (fun _ => R_eval) →
      ∀ q : S, |N.massActionVectorField κ x q| ≤ M_F := by
    intro x hx q
    simp only [massActionVectorField_apply]
    calc |∑ r : N.R, N.massActionRate κ r x * N.reactionVector r q|
        ≤ ∑ r : N.R, |N.massActionRate κ r x * N.reactionVector r q| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r : N.R, R_rate r * (M_step : ℝ) := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [abs_mul]
          have hmr_nn : 0 ≤ N.massActionRate κ r x := by
            unfold massActionRate Complex.massActionMonomial
            exact mul_nonneg (κ.positive r).le
              (Finset.prod_nonneg fun s _ => pow_nonneg (hx.1 s) _)
          have hmr_le : N.massActionRate κ r x ≤ R_rate r := by
            unfold massActionRate Complex.massActionMonomial
            refine mul_le_mul_of_nonneg_left ?_ (κ.positive r).le
            calc ∏ s : S, x s ^ ((N.reaction r).source s)
                ≤ ∏ _s : S, (R_eval + N.srcMol r + 1) ^ N.srcMol r := by
                  refine Finset.prod_le_prod₀ (fun s _ => pow_nonneg (hx.1 s) _) fun s _ => ?_
                  have hy : (N.reaction r).source s ≤ N.srcMol r :=
                    Finset.single_le_sum (f := fun s' => (N.reaction r).source s')
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
                  have h1 : (1 : ℝ) ≤ R_eval + N.srcMol r + 1 := by
                    have : (0 : ℝ) ≤ N.srcMol r := Nat.cast_nonneg _; linarith
                  calc x s ^ ((N.reaction r).source s)
                      ≤ (R_eval + N.srcMol r + 1) ^ ((N.reaction r).source s) :=
                        pow_le_pow_left₀ (hx.1 s) (by have := hx.2 s; have : (0 : ℝ) ≤ N.srcMol r := Nat.cast_nonneg _; linarith) _
                    _ ≤ (R_eval + N.srcMol r + 1) ^ N.srcMol r := pow_le_pow_right₀ h1 hy
              _ = ((R_eval + N.srcMol r + 1) ^ N.srcMol r) ^ d := by
                  rw [Finset.prod_const, Finset.card_univ, hd_def]
          rw [abs_of_nonneg hmr_nn]
          exact mul_le_mul hmr_le (hstep_le r q) (abs_nonneg _) (mul_nonneg (κ.positive r).le (by positivity))
      _ = M_F := by rw [← Finset.sum_mul, hM_F_def]
  -- 3. Recurrence constants `C_lip`, `C_var`
  set C_curv : ℝ := L_F * (d : ℝ) * M_F with hC_curv_def
  set C_lip : ℝ := 2 * (d : ℝ) * L_F / Λ₀ with hC_lip_def
  set C_var : ℝ :=
    (2 * (d : ℝ) * C_rate_err / Λ₀) +
    (2 * (d : ℝ) * C_curv / Λ₀ ^ 2) +
    ((d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) +
    (2 * (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) +
    (C_jump / Λ₀) with hC_var_def
  have hC_lip_nn : 0 ≤ C_lip := by positivity
  have hC_var_nn : 0 ≤ C_var := by positivity
  -- Choose `δ_init` and `V₀`
  set E_mult : ℝ := Real.exp (C_lip * T * Λ₀) with hE_mult_def
  have hE_mult_pos : 0 < E_mult := Real.exp_pos _
  set δ_init : ℝ := min (r_tube / 2) (r_tube / (2 * Real.sqrt E_mult)) with hδ_init_def
  have hδ_init_pos : 0 < δ_init :=
    lt_min (by positivity) (div_pos hr_tube_pos (by positivity))
  -- Threshold `V₀ ≥ 1`
  set V₀ : ℝ := max 1 (max (2 * (M_step : ℝ))
    (max (4 * E_mult * (T * Λ₀ * C_var + 1) / r_tube ^ 2)
      (2 * ((d : ℝ) * M_F + 1) / (Λ₀ * r_tube)))) with hV₀_def
  have hV₀_ge1 : 1 ≤ V₀ := le_max_left _ _
  refine ⟨δ_init, V₀, hδ_init_pos, hV₀_ge1, fun V hV hV_ge p hp0 hpsum hpcme n₀ hn₀ => ?_⟩
  have hV1 : 1 ≤ V := le_trans hV₀_ge1 hV_ge
  set κV := N.volumeScale κ V hV with hκV_def
  set Λ : ℝ := Λ₀ * V with hΛ_def
  have hΛ_pos : 0 < Λ := mul_pos hΛ₀_pos hV
  set h : ℝ := 1 / Λ with hh_def
  have hh_pos : 0 < h := div_pos one_pos hΛ_pos
  -- 4. Finite box `Box`, exit rate bound on `Box`, and killed uniformized kernel `P_V`
  set K_box : ℕ := ⌈R_big * V⌉₊ + 1 with hK_box_def
  let Box : Finset (S → ℕ) := Fintype.piFinset fun _ : S => Finset.range K_box
  have hBox_le : ∀ n ∈ Box, ∀ q : S, (n q : ℝ) ≤ R_eval * V := by
    intro n hn q
    have hq : n q < K_box := Finset.mem_range.mp ((Fintype.mem_piFinset.mp hn) q)
    have h1 : (n q : ℝ) ≤ (⌈R_big * V⌉₊ : ℝ) := by exact_mod_cast (by omega : n q ≤ ⌈R_big * V⌉₊)
    have h2 : (⌈R_big * V⌉₊ : ℝ) < R_big * V + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [hR_eval_def]; nlinarith
  have hmem_Box : ∀ n : S → ℕ, (∀ q : S, (n q : ℝ) ≤ R_big * V) → n ∈ Box := by
    intro n hn
    rw [Fintype.mem_piFinset]
    intro q
    rw [Finset.mem_range]
    have h1 : n q ≤ ⌈R_big * V⌉₊ := Nat.le_ceil _ |> fun h => by exact_mod_cast (hn q).trans h
    omega
  have hexit_le_Λ : ∀ n ∈ Box, N.exitRate κV n ≤ Λ := by
    intro n hn
    unfold exitRate
    calc ∑ r : N.R, N.stochasticMassActionRate κV n r
        = ∑ r : N.R, V * N.densRate κ V r n :=
          Finset.sum_congr rfl fun r _ => N.stochasticRate_volumeScale κ hV n r
      _ = V * ∑ r : N.R, N.densRate κ V r n := by rw [← Finset.mul_sum]
      _ ≤ V * Λ₀ := by
          refine mul_le_mul_of_nonneg_left ?_ hV.le
          have hsum : ∑ r : N.R, N.densRate κ V r n ≤ ∑ r : N.R, R_rate r :=
            Finset.sum_le_sum fun r _ => N.densRate_le κ r hV1 hR_eval_nn n (hBox_le n hn)
          linarith [hΛ₀_def]
      _ = Λ := by rw [hΛ_def]; ring
  let P_V : (S → ℕ) → (S → ℕ) → ℝ := fun n m =>
    if n ∈ Box ∧ m ∈ Box then
      (if n = m then 1 - N.exitRate κV n / Λ else 0) +
      ∑ r : N.R, if N.Enabled n r ∧ N.fireCount n r = m then
        N.stochasticMassActionRate κV n r / Λ else 0
    else 0
  have hPV_nn : ∀ n m, 0 ≤ P_V n m := by
    intro n m
    dsimp [P_V]
    split_ifs with hnm heq
    · have h1 : 0 ≤ 1 - N.exitRate κV n / Λ := by
        rw [sub_nonneg, div_le_one hΛ_pos]; exact hexit_le_Λ n hnm.1
      have h2 : 0 ≤ ∑ r : N.R, if N.Enabled n r ∧ N.fireCount n r = m then
          N.stochasticMassActionRate κV n r / Λ else 0 :=
        Finset.sum_nonneg fun r _ => by
          split_ifs
          · exact div_nonneg (N.stochasticMassActionRate_nonneg κV n r) hΛ_pos.le
          · exact le_rfl
      linarith
    · exact add_nonneg le_rfl (Finset.sum_nonneg fun r _ => by
        split_ifs
        · exact div_nonneg (N.stochasticMassActionRate_nonneg κV n r) hΛ_pos.le
        · exact le_rfl)
    · exact le_rfl
  -- Sub-invariance: `∑ n ∈ Box, p n * P_V n m ≤ p m` for all `m ∈ Box`
  have hsubinv : ∀ m ∈ Box, ∑ n ∈ Box, p n * P_V n m ≤ p m := by
    intro m hm
    have hsplit : ∑ n ∈ Box, p n * P_V n m =
        p m * (1 - N.exitRate κV m / Λ) +
        ∑ r : N.R, ∑ n ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
          p n * (N.stochasticMassActionRate κV n r / Λ) else 0) := by
      have h1 : ∀ n ∈ Box, p n * P_V n m =
          (if n = m then p n * (1 - N.exitRate κV n / Λ) else 0) +
          ∑ r : N.R, (if N.Enabled n r ∧ N.fireCount n r = m then
            p n * (N.stochasticMassActionRate κV n r / Λ) else 0) := by
        intro n hn
        simp only [P_V, hn, hm, and_self, ↓reduceIte, mul_add, Finset.mul_sum]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      rw [Finset.sum_ite_eq' Box m (fun n => p n * (1 - N.exitRate κV n / Λ)), if_pos hm]
    rw [hsplit]
    have hinflow : ∀ r : N.R, ∑ n ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
        p n * (N.stochasticMassActionRate κV n r / Λ) else 0) ≤
        N.cmeInflow κV p m r / Λ := by
      intro r
      by_cases htgt : ∀ q, (N.reaction r).target q ≤ m q
      · have hpred_eq : ∀ n ∈ Box, (N.Enabled n r ∧ N.fireCount n r = m) →
            n = N.predCount m r := fun n _ ⟨hen, hfm⟩ => by
          rw [← hfm, N.predCount_fireCount hen]
        have hsum_le : ∑ n ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
            p n * (N.stochasticMassActionRate κV n r / Λ) else 0) ≤
            p (N.predCount m r) * (N.stochasticMassActionRate κV (N.predCount m r) r / Λ) := by
          by_cases hpre_mem : N.predCount m r ∈ Box
          · rw [Finset.sum_eq_single (N.predCount m r)]
            · split_ifs
              · exact le_rfl
              · exact mul_nonneg (hp0 _) (div_nonneg (N.stochasticMassActionRate_nonneg κV _ _) hΛ_pos.le)
            · intro n hn hne
              rw [if_neg fun h => hne (hpred_eq n hn h)]
            · intro h; exact absurd hpre_mem h
          · rw [Finset.sum_eq_zero fun n hn => if_neg fun h => hpre_mem (hpred_eq n hn h ▸ hn)]
            exact mul_nonneg (hp0 _) (div_nonneg (N.stochasticMassActionRate_nonneg κV _ _) hΛ_pos.le)
        refine hsum_le.trans (le_of_eq ?_)
        simp only [cmeInflow, htgt, implies_true, ↓reduceIte]; ring
      · rw [Finset.sum_eq_zero fun n _ => if_neg fun ⟨hen, hfm⟩ =>
            htgt (fun q => hfm ▸ N.target_le_fireCount hen q)]
        simp only [cmeInflow, htgt, ↓reduceIte, zero_div, le_refl]
    have hsum_in : ∑ r : N.R, ∑ n ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
        p n * (N.stochasticMassActionRate κV n r / Λ) else 0) ≤
        p m * N.exitRate κV m / Λ := by
      calc _ ≤ ∑ r : N.R, N.cmeInflow κV p m r / Λ := Finset.sum_le_sum fun r _ => hinflow r
        _ = (∑ r : N.R, N.cmeInflow κV p m r) / Λ := (Finset.sum_div _ _ _).symm
        _ = p m * N.exitRate κV m / Λ := by rw [hpcme m]; rfl
    have heq : p m * (1 - N.exitRate κV m / Λ) + p m * N.exitRate κV m / Λ = p m := by ring
    linarith
  -- 5. Discrete time grid `t j = j * h` up to `K_steps = ⌊T * Λ⌋₊`
  set K_steps : ℕ := ⌊T * Λ⌋₊ with hK_steps_def
  let tgrid : ℕ → ℝ := fun j => (j : ℝ) * h
  have htgrid_mem : ∀ j : ℕ, j ≤ K_steps → tgrid j ∈ Set.Icc 0 T := by
    intro j hj
    refine ⟨by positivity, ?_⟩
    have hj1 : (j : ℝ) ≤ (K_steps : ℝ) := by exact_mod_cast hj
    have hj2 : (K_steps : ℝ) ≤ T * Λ := Nat.floor_le (by positivity)
    dsimp [tgrid, h]
    calc (j : ℝ) * (1 / Λ) ≤ (T * Λ) * (1 / Λ) :=
          mul_le_mul_of_nonneg_right (hj1.trans hj2) (by positivity)
      _ = T := by field_simp [hΛ_pos.ne']
  -- Tube at step `j`
  let Tube : ℕ → Finset (S → ℕ) := fun j =>
    Box.filter fun n => ∑ q : S, ((n q : ℝ) / V - γ (tgrid j) q) ^ 2 < r_tube ^ 2
  -- Any `n ∈ Tube j` (for `j ≤ K_steps`) has all enabled `fireCount n r ∈ Box`!
  have htube_fire_mem : ∀ j : ℕ, j ≤ K_steps → ∀ n ∈ Tube j, ∀ r : N.R,
      N.Enabled n r → N.fireCount n r ∈ Box := by
    intro j hj n hn r hen
    refine hmem_Box (N.fireCount n r) fun q => ?_
    have hsq := (Finset.mem_filter.mp hn).2
    have hq_sq : ((n q : ℝ) / V - γ (tgrid j) q) ^ 2 < r_tube ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun q' => ((n q' : ℝ) / V - γ (tgrid j) q') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ q)) hsq
    have hq_abs : |(n q : ℝ) / V - γ (tgrid j) q| < r_tube := by
      have := sq_lt_sq.mp hq_sq; rwa [abs_of_pos hr_tube_pos] at this
    have hnq : (n q : ℝ) / V ≤ R_box + 1 / 2 := by
      have h1 := (hγ_box (tgrid j) (htgrid_mem j hj) q).2
      have h2 := le_abs_self ((n q : ℝ) / V - γ (tgrid j) q)
      linarith [hr_tube_le_half]
    have hfire_sub : (N.fireCount n r q : ℝ) - (n q : ℝ) = N.reactionVector r q := by
      have h1 : N.fireCount n r = N.jumpNextCount n r := by
        funext s; rw [N.fireCount_of_enabled hen]; rfl
      rw [h1]; exact congrFun (jumpNextCount_cast_sub_eq N hen) q
    have hM_le_V : (M_step : ℝ) ≤ V / 2 := by
      have h1 : 2 * (M_step : ℝ) ≤ V := le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hV_ge
      linarith
    have hstep_q := le_abs_self (N.reactionVector r q)
    have hstep_M := hstep_le r q
    have hnqV : (n q : ℝ) ≤ (R_box + 1 / 2) * V := (div_le_iff₀ hV).mp hnq
    rw [hR_big_def]
    linarith
  -- Expectation of any function `g` under `P_V n ·` for `n ∈ Tube j` (exact row sum 1!)
  have hPV_expect : ∀ j : ℕ, j ≤ K_steps → ∀ n ∈ Tube j, ∀ g : (S → ℕ) → ℝ,
      ∑ m ∈ Box, P_V n m * g m =
        g n + (1 / Λ) * ∑ r : N.R, N.stochasticMassActionRate κV n r * (g (N.fireCount n r) - g n) := by
    intro j hj n hn g
    have hn_box : n ∈ Box := (Finset.mem_filter.mp hn).1
    have h1 : ∑ m ∈ Box, P_V n m * g m =
        (1 - N.exitRate κV n / Λ) * g n +
        ∑ r : N.R, ∑ m ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
          (N.stochasticMassActionRate κV n r / Λ) * g m else 0) := by
      have hterm : ∀ m ∈ Box, P_V n m * g m =
          (if n = m then (1 - N.exitRate κV n / Λ) * g m else 0) +
          ∑ r : N.R, (if N.Enabled n r ∧ N.fireCount n r = m then
            (N.stochasticMassActionRate κV n r / Λ) * g m else 0) := by
        intro m hm
        simp only [P_V, hn_box, hm, and_self, ↓reduceIte, add_mul, Finset.sum_mul]
        congr 1
        · split_ifs <;> ring
        · refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      have heq' : ∀ m ∈ Box, (if n = m then (1 - N.exitRate κV n / Λ) * g m else 0) =
          (if m = n then (1 - N.exitRate κV n / Λ) * g m else 0) := fun m _ => by
        by_cases hnm : n = m <;> simp [hnm, eq_comm]
      rw [Finset.sum_congr rfl heq', Finset.sum_ite_eq' Box n, if_pos hn_box]
    rw [h1]
    have hinner : ∀ r : N.R, ∑ m ∈ Box, (if N.Enabled n r ∧ N.fireCount n r = m then
        (N.stochasticMassActionRate κV n r / Λ) * g m else 0) =
        (N.stochasticMassActionRate κV n r / Λ) * g (N.fireCount n r) := by
      intro r
      by_cases hen : N.Enabled n r
      · have hfm : N.fireCount n r ∈ Box := htube_fire_mem j hj n hn r hen
        rw [Finset.sum_eq_single (N.fireCount n r)]
        · simp [hen]
        · intro m _ hne; exact if_neg fun h => hne h.2.symm
        · intro h; exact absurd hfm h
      · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV n r hen, zero_div, zero_mul]
        exact Finset.sum_eq_zero fun m _ => if_neg fun h => hen h.1
    simp_rw [hinner]
    unfold exitRate
    rw [Finset.mul_sum, Finset.sum_div]
    have h2 : (1 - (∑ r : N.R, N.stochasticMassActionRate κV n r / Λ)) * g n =
        g n - ∑ r : N.R, (N.stochasticMassActionRate κV n r / Λ) * g n := by
      rw [sub_mul, one_mul, Finset.sum_mul]
    rw [h2]
    have hrearr : g n - (∑ r : N.R, N.stochasticMassActionRate κV n r / Λ * g n) +
        ∑ r : N.R, N.stochasticMassActionRate κV n r / Λ * g (N.fireCount n r) =
        g n + ((∑ r : N.R, N.stochasticMassActionRate κV n r / Λ * g (N.fireCount n r)) -
          ∑ r : N.R, N.stochasticMassActionRate κV n r / Λ * g n) := by ring
    rw [hrearr, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  -- 6. One-step expected squared tracking error from any `n ∈ Tube j` (for `j < K_steps`)
  have hone_step : ∀ j : ℕ, j + 1 ≤ K_steps → ∀ n ∈ Tube j,
      ∑ m ∈ Box, P_V n m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 ≤
        (1 + C_lip / V) * (∑ q : S, ((n q : ℝ) / V - γ (tgrid j) q) ^ 2) + C_var / V ^ 2 := by
    intro j hj1 n hn
    have hj : j ≤ K_steps := Nat.le_of_succ_le hj1
    have hn_box : n ∈ Box := (Finset.mem_filter.mp hn).1
    have hsq_n := (Finset.mem_filter.mp hn).2
    let x : Concentration S := fun q => (n q : ℝ) / V
    let y : Concentration S := γ (tgrid j)
    let y' : Concentration S := γ (tgrid (j + 1))
    let e : S → ℝ := fun q => x q - y q
    let Δ : S → ℝ := fun q => y' q - y q
    -- `x ∈ [0, R_eval]^S` and `y ∈ [0, R_eval]^S`
    have hx_mem : x ∈ Set.Icc (0 : Concentration S) (fun _ => R_eval) :=
      ⟨fun q => div_nonneg (Nat.cast_nonneg _) hV.le,
       fun q => (div_le_iff₀ hV).mpr (hBox_le n hn_box q)⟩
    have hy_mem : y ∈ Set.Icc (0 : Concentration S) (fun _ => R_eval) :=
      ⟨fun q => (hγ_box (tgrid j) (htgrid_mem j hj) q).1,
       fun q => le_trans (hγ_box (tgrid j) (htgrid_mem j hj) q).2 (by linarith)⟩
    have he_le1 : ∀ q : S, |e q| ≤ 1 := fun q => by
      have hq_sq : (e q) ^ 2 < r_tube ^ 2 :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun q' => (e q') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)) hsq_n
      have habs : |e q| < r_tube := by
        have := sq_lt_sq.mp hq_sq; rwa [abs_of_pos hr_tube_pos] at this
      linarith [hr_tube_le_half]
    -- Apply `hPV_expect` to `g m = ∑ q, (m q / V - y' q)^2`
    rw [hPV_expect j hj n hn (fun m => ∑ q : S, ((m q : ℝ) / V - y' q) ^ 2)]
    -- Expand `g (fireCount n r) - g n` for each enabled `r`
    have hdiff_r : ∀ r : N.R,
        N.stochasticMassActionRate κV n r *
          ((∑ q : S, ((N.fireCount n r q : ℝ) / V - y' q) ^ 2) -
            (∑ q : S, (x q - y' q) ^ 2)) =
        V * N.densRate κ V r n *
          ((2 / V) * (∑ q : S, (e q - Δ q) * N.reactionVector r q) +
            (1 / V ^ 2) * (∑ q : S, (N.reactionVector r q) ^ 2)) := by
      intro r
      by_cases hen : N.Enabled n r
      · rw [N.stochasticRate_volumeScale κ hV n r]
        congr 1
        rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hfire : (N.fireCount n r q : ℝ) / V = x q + N.reactionVector r q / V := by
          have h1 : N.fireCount n r = N.jumpNextCount n r := by
            funext s; rw [N.fireCount_of_enabled hen]; rfl
          have h2 := congrFun (jumpNextCount_cast_sub_eq N hen) q
          have h2' : (N.jumpNextCount n r q : ℝ) = (n q : ℝ) + N.reactionVector r q := by linarith
          rw [h1, h2']; dsimp [x]; ring
        have heΔ : x q - y' q = e q - Δ q := by dsimp [e, Δ]; ring
        rw [hfire, show x q + N.reactionVector r q / V - y' q = (e q - Δ q) + N.reactionVector r q / V by linarith, heΔ]
        ring
      · have h0 := N.stochasticMassActionRate_eq_zero_of_not_enabled κV n r hen
        have h0' : N.densRate κ V r n = 0 := by
          have := N.stochasticRate_volumeScale κ hV n r
          rw [h0] at this; exact (mul_eq_zero.mp this.symm).resolve_left hV.ne'
        rw [h0, h0']; ring
    change (∑ q : S, (x q - y' q) ^ 2) +
        (1 / Λ) * ∑ r : N.R, N.stochasticMassActionRate κV n r *
          ((∑ q : S, ((N.fireCount n r q : ℝ) / V - y' q) ^ 2) -
            (∑ q : S, (x q - y' q) ^ 2)) ≤ _
    simp_rw [hdiff_r]
    -- Separate the drift and jump-variance parts
    have hsplit_all :
        (∑ q : S, (x q - y' q) ^ 2) +
          (1 / Λ) * ∑ r : N.R, V * N.densRate κ V r n *
            ((2 / V) * (∑ q : S, (e q - Δ q) * N.reactionVector r q) +
              (1 / V ^ 2) * (∑ q : S, (N.reactionVector r q) ^ 2)) =
        (∑ q : S, (e q) ^ 2) +
        (∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q)) +
        (∑ q : S, (Δ q) ^ 2) -
        (∑ q : S, 2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))) +
        (1 / (Λ₀ * V ^ 2)) * ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2 := by
      have h1 : ∀ q : S, (x q - y' q) ^ 2 = (e q) ^ 2 - 2 * e q * Δ q + (Δ q) ^ 2 := fun q => by
        dsimp [e, Δ]; ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h2 : (1 / Λ) * ∑ r : N.R, V * N.densRate κ V r n *
            ((2 / V) * (∑ q : S, (e q - Δ q) * N.reactionVector r q) +
              (1 / V ^ 2) * (∑ q : S, (N.reactionVector r q) ^ 2)) =
          (∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))) -
          (∑ q : S, 2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))) +
          (1 / (Λ₀ * V ^ 2)) * ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2 := by
        have hdist : ∑ r : N.R, V * N.densRate κ V r n *
              ((2 / V) * (∑ q : S, (e q - Δ q) * N.reactionVector r q) +
                (1 / V ^ 2) * (∑ q : S, (N.reactionVector r q) ^ 2)) =
            (∑ r : N.R, 2 * N.densRate κ V r n * ∑ q : S, (e q - Δ q) * N.reactionVector r q) +
            (1 / V) * ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2 := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by field_simp [hV.ne']
        rw [hdist, mul_add]
        congr 1
        · rw [Finset.mul_sum]
          have hswap : (∑ r : N.R, (1 / Λ) * (2 * N.densRate κ V r n *
                ∑ q : S, (e q - Δ q) * N.reactionVector r q)) =
              ∑ q : S, (2 * e q * (h * ∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) -
                2 * Δ q * (h * ∑ r : N.R, N.densRate κ V r n * N.reactionVector r q)) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => by rw [hh_def]; ring
          rw [hswap, Finset.sum_sub_distrib]
        · rw [← mul_assoc, hΛ_def]; field_simp [hΛ₀_pos.ne', hV.ne']
      rw [h2]
      have h3 : (∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q)) =
          (∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))) -
          (∑ q : S, 2 * e q * Δ q) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun q _ => by ring
      rw [h3]; ring
    rw [hsplit_all]
    -- Bound each of the 4 error/drift terms cleanly!
    have ht_diff : tgrid (j + 1) - tgrid j = h := by dsimp [tgrid]; push_cast; ring
    have ht_le : tgrid j ≤ tgrid (j + 1) := by linarith [hh_pos]
    have hsub_Icc : Set.Icc (tgrid j) (tgrid (j + 1)) ⊆ Set.Icc 0 T := fun τ hτ =>
      ⟨le_trans (htgrid_mem j hj).1 hτ.1, le_trans hτ.2 (htgrid_mem (j + 1) hj1).2⟩
    -- (a) ODE Euler curvature error `|Δ q - h * F(y) q| ≤ h^2 * C_curv`
    have hcurv_q : ∀ q : S, |Δ q - h * N.massActionVectorField κ y q| ≤ h ^ 2 * C_curv := by
      intro q
      have h1 := ode_euler_error N κ ht_le hM_F_nn hL_F_nn
        (fun τ hτ => hγd τ (hsub_Icc hτ))
        (fun τ hτ s => hF_bdd_box (γ τ)
          ⟨fun u => (hγ_box τ (hsub_Icc hτ) u).1,
           fun u => le_trans (hγ_box τ (hsub_Icc hτ) u).2 (by linarith)⟩ s)
        (fun τ hτ s => hF_lip_coord (γ τ) y
          ⟨fun u => (hγ_box τ (hsub_Icc hτ) u).1,
           fun u => le_trans (hγ_box τ (hsub_Icc hτ) u).2 (by linarith)⟩ hy_mem s) q
      rw [ht_diff] at h1
      exact h1
    -- (b) `|Δ q| ≤ h * M_F`
    have hΔ_bd : ∀ q : S, |Δ q| ≤ h * M_F := by
      intro q
      have hmvt := mvt_abs_le ht_le (fun τ hτ => (hasDerivAt_pi.mp (hγd τ (hsub_Icc hτ))) q)
        (fun τ hτ => hF_bdd_box (γ τ)
          ⟨fun u => (hγ_box τ (hsub_Icc hτ) u).1,
           fun u => le_trans (hγ_box τ (hsub_Icc hτ) u).2 (by linarith)⟩ q)
      rw [ht_diff, mul_comm] at hmvt
      exact hmvt
    -- (c) `|F_dens(n) q| ≤ M_F` and `|F_dens(n) q - F(x) q| ≤ C_rate_err / V`
    have hFdens_bd : ∀ q : S, |∑ r : N.R, N.densRate κ V r n * N.reactionVector r q| ≤ M_F := by
      intro q
      calc |∑ r : N.R, N.densRate κ V r n * N.reactionVector r q|
          ≤ ∑ r : N.R, |N.densRate κ V r n * N.reactionVector r q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : N.R, R_rate r * (M_step : ℝ) := by
            refine Finset.sum_le_sum fun r _ => ?_
            rw [abs_mul, abs_of_nonneg (N.densRate_nonneg κ hV r n)]
            exact mul_le_mul (N.densRate_le κ r hV1 hR_eval_nn n (hBox_le n hn_box))
              (hstep_le r q) (abs_nonneg _) (mul_nonneg (κ.positive r).le (by positivity))
        _ = M_F := by rw [← Finset.sum_mul, hM_F_def]
    have hFdens_err : ∀ q : S,
        |(∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q| ≤
          C_rate_err / V := by
      intro q
      simp only [massActionVectorField_apply, ← Finset.sum_sub_distrib, hC_rate_err_def, Finset.sum_div]
      calc |∑ r : N.R, (N.densRate κ V r n * N.reactionVector r q -
              N.massActionRate κ r x * N.reactionVector r q)|
          ≤ ∑ r : N.R, |N.densRate κ V r n * N.reactionVector r q -
              N.massActionRate κ r x * N.reactionVector r q| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : N.R, R_err r * (M_step : ℝ) / V := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hfac : N.densRate κ V r n * N.reactionVector r q -
                N.massActionRate κ r x * N.reactionVector r q =
                (N.densRate κ V r n - N.massActionRate κ r x) * N.reactionVector r q := by ring
            rw [hfac, abs_mul]
            have hr := N.abs_densRate_sub κ r hV1 hR_eval_nn n (hBox_le n hn_box)
            calc |N.densRate κ V r n - N.massActionRate κ r x| * |N.reactionVector r q|
                ≤ (R_err r / V) * (M_step : ℝ) :=
                  mul_le_mul hr (hstep_le r q) (abs_nonneg _)
                    (div_nonneg (mul_nonneg (κ.positive r).le (by positivity)) hV.le)
              _ = R_err r * (M_step : ℝ) / V := by ring
    -- Bound Term 1: `∑ q, 2 * e q * (h * F_dens(n) q - Δ q)`
    have hTerm1 : ∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q) ≤
        (C_lip / V) * (∑ q : S, (e q) ^ 2) +
          (2 * (d : ℝ) * C_rate_err / Λ₀ + 2 * (d : ℝ) * C_curv / Λ₀ ^ 2) / V ^ 2 := by
      have hq_pt : ∀ q : S,
          2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q) ≤
          2 * h * L_F * |e q| * (∑ s : S, |e s|) +
            2 * h * (C_rate_err / V) + 2 * h ^ 2 * C_curv := by
        intro q
        have hdecomp : h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q =
            h * ((∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q) +
            h * (N.massActionVectorField κ x q - N.massActionVectorField κ y q) -
            (Δ q - h * N.massActionVectorField κ y q) := by ring
        have habs_le : |h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q| ≤
            h * (C_rate_err / V) + h * (L_F * ∑ s : S, |e s|) + h ^ 2 * C_curv := by
          rw [hdecomp]
          calc |h * ((∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q) +
                h * (N.massActionVectorField κ x q - N.massActionVectorField κ y q) -
                (Δ q - h * N.massActionVectorField κ y q)|
              ≤ |h * ((∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q)| +
                |h * (N.massActionVectorField κ x q - N.massActionVectorField κ y q)| +
                |Δ q - h * N.massActionVectorField κ y q| := by
                have h1 := abs_sub (h * ((∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q) +
                  h * (N.massActionVectorField κ x q - N.massActionVectorField κ y q))
                  (Δ q - h * N.massActionVectorField κ y q)
                have h2 := abs_add_le (h * ((∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - N.massActionVectorField κ x q))
                  (h * (N.massActionVectorField κ x q - N.massActionVectorField κ y q))
                linarith
            _ ≤ h * (C_rate_err / V) + h * (L_F * ∑ s : S, |e s|) + h ^ 2 * C_curv := by
                rw [abs_mul, abs_mul, abs_of_pos hh_pos]
                have h1 := mul_le_mul_of_nonneg_left (hFdens_err q) hh_pos.le
                have h2 := mul_le_mul_of_nonneg_left (hF_lip_coord x y hx_mem hy_mem q) hh_pos.le
                have h3 := hcurv_q q
                linarith
        have hmul_e : 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q) ≤
            2 * |e q| * (h * (C_rate_err / V) + h * (L_F * ∑ s : S, |e s|) + h ^ 2 * C_curv) := by
          calc 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q)
              ≤ |2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q)| :=
                le_abs_self _
            _ = 2 * |e q| * |h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q| := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            _ ≤ 2 * |e q| * (h * (C_rate_err / V) + h * (L_F * ∑ s : S, |e s|) + h ^ 2 * C_curv) :=
                mul_le_mul_of_nonneg_left habs_le (by positivity)
        have he1 := he_le1 q
        have hterm_a : 2 * |e q| * (h * (C_rate_err / V)) ≤ 2 * h * (C_rate_err / V) := by
          have := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 2 * (h * (C_rate_err / V)) by positivity)
          linarith
        have hterm_b : 2 * |e q| * (h ^ 2 * C_curv) ≤ 2 * h ^ 2 * C_curv := by
          have := mul_le_mul_of_nonneg_right he1 (show 0 ≤ 2 * (h ^ 2 * C_curv) by positivity)
          linarith
        linarith
      calc ∑ q : S, 2 * e q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q) - Δ q)
          ≤ ∑ q : S, (2 * h * L_F * |e q| * (∑ s : S, |e s|) +
              2 * h * (C_rate_err / V) + 2 * h ^ 2 * C_curv) :=
            Finset.sum_le_sum fun q _ => hq_pt q
        _ = 2 * h * L_F * (∑ s : S, |e s|) ^ 2 +
              (d : ℝ) * (2 * h * (C_rate_err / V) + 2 * h ^ 2 * C_curv) := by
            simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hd_def, nsmul_eq_mul]
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
        _ ≤ 2 * h * L_F * ((d : ℝ) * ∑ q : S, (e q) ^ 2) +
              (d : ℝ) * (2 * h * (C_rate_err / V) + 2 * h ^ 2 * C_curv) := by
            have hcs : (∑ s : S, |e s|) ^ 2 ≤ (d : ℝ) * ∑ q : S, (e q) ^ 2 := by
              have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset S)) (f := fun s => |e s|)
              simpa [Finset.card_univ, hd_def, sq_abs] using h1
            exact add_le_add (mul_le_mul_of_nonneg_left hcs (by positivity)) le_rfl
        _ = (C_lip / V) * (∑ q : S, (e q) ^ 2) +
              (2 * (d : ℝ) * C_rate_err / Λ₀ + 2 * (d : ℝ) * C_curv / Λ₀ ^ 2) / V ^ 2 := by
            rw [hh_def, hΛ_def, hC_lip_def]; field_simp [hΛ₀_pos.ne', hV.ne']
    -- Bound Term 2: `∑ q, (Δ q)^2 ≤ (d * M_F^2 / Λ₀^2) / V^2`
    have hTerm2 : ∑ q : S, (Δ q) ^ 2 ≤ ((d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 := by
      calc ∑ q : S, (Δ q) ^ 2
          ≤ ∑ _q : S, (h * M_F) ^ 2 := Finset.sum_le_sum fun q _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hΔ_bd q) 2
        _ = (d : ℝ) * (h * M_F) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hd_def, nsmul_eq_mul]
        _ = ((d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 := by rw [hh_def, hΛ_def]; field_simp [hΛ₀_pos.ne', hV.ne']
    -- Bound Term 3: `-∑ q, 2 * Δ q * (h * F_dens(n) q) ≤ (2 * d * M_F^2 / Λ₀^2) / V^2`
    have hTerm3 : -(∑ q : S, 2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))) ≤
        (2 * (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 := by
      calc -(∑ q : S, 2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q)))
          ≤ |∑ q : S, 2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))| :=
            neg_le_abs _
        _ ≤ ∑ q : S, |2 * Δ q * (h * (∑ r : N.R, N.densRate κ V r n * N.reactionVector r q))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q : S, 2 * (h * M_F) * (h * M_F) := by
            refine Finset.sum_le_sum fun q _ => ?_
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hh_pos]
            exact mul_le_mul (mul_le_mul_of_nonneg_left (hΔ_bd q) (by norm_num))
              (mul_le_mul_of_nonneg_left (hFdens_bd q) hh_pos.le) (by positivity) (by positivity)
        _ = (d : ℝ) * (2 * (h * M_F) * (h * M_F)) := by
            rw [Finset.sum_const, Finset.card_univ, hd_def, nsmul_eq_mul]
        _ = (2 * (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 := by
            rw [hh_def, hΛ_def]; field_simp [hΛ₀_pos.ne', hV.ne']
    -- Bound Term 4: jump variance `≤ (C_jump / Λ₀) / V^2`
    have hTerm4 : (1 / (Λ₀ * V ^ 2)) * ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2 ≤
        (C_jump / Λ₀) / V ^ 2 := by
      have hsum : ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2 ≤ C_jump :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right
          (N.densRate_le κ r hV1 hR_eval_nn n (hBox_le n hn_box))
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      calc (1 / (Λ₀ * V ^ 2)) * ∑ r : N.R, N.densRate κ V r n * ∑ q : S, (N.reactionVector r q) ^ 2
          ≤ (1 / (Λ₀ * V ^ 2)) * C_jump := mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (C_jump / Λ₀) / V ^ 2 := by ring
    -- Combine all 4 bounds!
    rw [hC_var_def]
    have hcomb : (2 * (d : ℝ) * C_rate_err / Λ₀ + 2 * (d : ℝ) * C_curv / Λ₀ ^ 2) / V ^ 2 +
        ((d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 + (2 * (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2) / V ^ 2 +
        (C_jump / Λ₀) / V ^ 2 =
        (2 * (d : ℝ) * C_rate_err / Λ₀ + 2 * (d : ℝ) * C_curv / Λ₀ ^ 2 +
          (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2 + 2 * (d : ℝ) * M_F ^ 2 / Λ₀ ^ 2 + C_jump / Λ₀) / V ^ 2 := by ring
    linarith [hTerm1, hTerm2, hTerm3, hTerm4, hcomb]
  -- 7. Tube-killed sub-distribution `μ j` and frozen tracking error `E j`
  let μ : ℕ → (S → ℕ) → ℝ := Nat.rec
    (fun m => if m = n₀ then 1 else 0)
    (fun j prev m => ∑ n ∈ Tube j, prev n * P_V n m)
  have hμ_nn : ∀ j m, 0 ≤ μ j m := by
    intro j
    induction j with
    | zero => intro m; dsimp [μ]; split_ifs <;> norm_num
    | succ j ih => intro m; exact Finset.sum_nonneg fun n _ => mul_nonneg (ih n) (hPV_nn n m)
  -- `n₀ ∈ Tube 0`
  have hn₀_in_Tube0 : n₀ ∈ Tube 0 := by
    have hsq0 : ∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2 < r_tube ^ 2 := by
      have hδlt : δ_init ^ 2 < r_tube ^ 2 := by
        have h1 : δ_init ≤ r_tube / 2 := min_le_left _ _
        nlinarith [hδ_init_pos, hr_tube_pos]
      linarith [hn₀]
    refine Finset.mem_filter.mpr ⟨hmem_Box n₀ fun q => ?_, by simpa [tgrid] using hsq0⟩
    have hq_sq : ((n₀ q : ℝ) / V - γ 0 q) ^ 2 < r_tube ^ 2 :=
      lt_of_le_of_lt (Finset.single_le_sum (f := fun q' => ((n₀ q' : ℝ) / V - γ 0 q') ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ q)) hsq0
    have hq_abs : |(n₀ q : ℝ) / V - γ 0 q| < r_tube := by
      have := sq_lt_sq.mp hq_sq; rwa [abs_of_pos hr_tube_pos] at this
    have h1 := (hγ_box 0 ⟨le_rfl, hT⟩ q).2
    have h2 := le_abs_self ((n₀ q : ℝ) / V - γ 0 q)
    have h3 : (n₀ q : ℝ) / V ≤ R_big := by rw [hR_big_def]; linarith [hr_tube_le_half]
    exact (div_le_iff₀ hV).mp h3
  -- Sub-invariance of `μ j`: `p n₀ * μ j m ≤ p m` for all `j` and `m ∈ Box`
  -- Proof: `∑ m ∈ Box, p n₀ * μ j m`? Better: by induction on `j`, `p n₀ * μ j m ≤ p m`!
  -- Wait: for `j = 0`, `p n₀ * (if m = n₀ then 1 else 0) ≤ p m`; for `j+1`,
  -- `p n₀ * μ (j+1) m = ∑ n ∈ Tube j, (p n₀ * μ j n) * P_V n m ≤ ∑ n ∈ Box, p n * P_V n m ≤ p m`!
  have hμ_sub_p : ∀ j : ℕ, ∀ m ∈ Box, p n₀ * μ j m ≤ p m := by
    intro j
    induction j with
    | zero =>
        intro m _
        dsimp [μ]
        split_ifs with h
        · subst h; linarith
        · rw [mul_zero]; exact hp0 m
    | succ j ih =>
        intro m hm
        change p n₀ * ∑ n ∈ Tube j, μ j n * P_V n m ≤ p m
        rw [Finset.mul_sum]
        calc ∑ n ∈ Tube j, p n₀ * (μ j n * P_V n m)
            = ∑ n ∈ Tube j, (p n₀ * μ j n) * P_V n m :=
              Finset.sum_congr rfl fun n _ => by ring
          _ ≤ ∑ n ∈ Tube j, p n * P_V n m :=
              Finset.sum_le_sum fun n hn =>
                mul_le_mul_of_nonneg_right (ih n (Finset.mem_filter.mp hn).1) (hPV_nn n m)
          _ ≤ ∑ n ∈ Box, p n * P_V n m :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
                mul_nonneg (hp0 n) (hPV_nn n m)
          _ ≤ p m := hsubinv m hm
  -- Total mass of `μ (j+1)` on `Box` equals mass of `μ j` on `Tube j`
  have hμ_mass_step : ∀ j : ℕ, j ≤ K_steps →
      ∑ m ∈ Box, μ (j + 1) m = ∑ n ∈ Tube j, μ j n := by
    intro j hj
    change ∑ m ∈ Box, ∑ n ∈ Tube j, μ j n * P_V n m = ∑ n ∈ Tube j, μ j n
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [← Finset.mul_sum]
    have hrow1 : ∑ m ∈ Box, P_V n m = 1 := by
      have := hPV_expect j hj n hn (fun _ => 1)
      simpa using this
    rw [hrow1, mul_one]
  -- Define `q_exit j = 1 - ∑ m ∈ Tube j, μ j m` and `E j`
  let q_exit : ℕ → ℝ := fun j => 1 - ∑ m ∈ Tube j, μ j m
  let E : ℕ → ℝ := fun j =>
    (∑ m ∈ Tube j, μ j m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid j) q) ^ 2) + r_tube ^ 2 * q_exit j
  have hq_exit_0 : q_exit 0 = 0 := by
    dsimp [q_exit, μ]
    rw [Finset.sum_ite_eq' (Tube 0) n₀ (fun _ => (1 : ℝ)), ite_eq_left_iff.mpr (fun h => absurd hn₀_in_Tube0 h), sub_self]
  have hE0_eq : E 0 = ∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2 := by
    dsimp [E]
    rw [hq_exit_0, mul_zero, add_zero]
    dsimp [μ, tgrid]
    rw [Finset.sum_eq_single n₀]
    · simp
    · intro m _ hne; simp [hne]
    · intro h; exact absurd hn₀_in_Tube0 h
  have hμ_le1_all : ∀ j : ℕ, j ≤ K_steps → ∑ n ∈ Tube j, μ j n ≤ 1 := by
    intro j
    induction j with
    | zero =>
        intro _
        dsimp [μ]
        rw [Finset.sum_ite_eq' (Tube 0) n₀ (fun _ => (1 : ℝ)), ite_eq_left hn₀_in_Tube0]
    | succ k ihk =>
        intro hk1
        have hk : k ≤ K_steps := Nat.le_of_succ_le hk1
        calc ∑ n ∈ Tube (k + 1), μ (k + 1) n
            ≤ ∑ n ∈ Box, μ (k + 1) n :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ =>
                hμ_nn (k + 1) n
          _ = ∑ n ∈ Tube k, μ k n := hμ_mass_step k hk
          _ ≤ 1 := ihk hk
  -- Recurrence step for `E` (valid for `j < K_steps`, pad by constant after `K_steps`)
  let E_pad : ℕ → ℝ := fun j => if j ≤ K_steps then E j else 0
  have hE_rec : ∀ j : ℕ, E_pad (j + 1) ≤ (1 + C_lip / V) * E_pad j + C_var / V ^ 2 := by
    intro j
    by_cases hj1 : j + 1 ≤ K_steps
    · have hj : j ≤ K_steps := Nat.le_of_succ_le hj1
      simp only [E_pad, hj1, hj, ↓reduceIte]
      have hdiff_q : q_exit (j + 1) - q_exit j =
          ∑ m ∈ Box.filter (fun m => ¬ (∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 < r_tube ^ 2)),
            μ (j + 1) m := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Box
          (fun m => ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 < r_tube ^ 2) (μ (j + 1))
        have htot := hμ_mass_step j hj
        dsimp [q_exit, Tube]
        linarith
      have hE_le_box : E (j + 1) ≤
          (∑ m ∈ Box, μ (j + 1) m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2) +
            r_tube ^ 2 * q_exit j := by
        have hsplit := Finset.sum_filter_add_sum_filter_not Box
          (fun m => ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 < r_tube ^ 2)
          (fun m => μ (j + 1) m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2)
        have hbad : r_tube ^ 2 * (q_exit (j + 1) - q_exit j) ≤
            ∑ m ∈ Box.filter (fun m => ¬ (∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 < r_tube ^ 2)),
              μ (j + 1) m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 := by
          rw [hdiff_q, Finset.mul_sum]
          refine Finset.sum_le_sum fun m hm => ?_
          have hge : r_tube ^ 2 ≤ ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 :=
            not_lt.mp (Finset.mem_filter.mp hm).2
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left hge (hμ_nn (j + 1) m)
        dsimp [E, Tube]
        linarith
      have hbox_step : ∑ m ∈ Box, μ (j + 1) m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 ≤
          (1 + C_lip / V) * (∑ n ∈ Tube j, μ j n * ∑ q : S, ((n q : ℝ) / V - γ (tgrid j) q) ^ 2) +
            (∑ n ∈ Tube j, μ j n) * (C_var / V ^ 2) := by
        change ∑ m ∈ Box, (∑ n ∈ Tube j, μ j n * P_V n m) *
            (∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2) ≤ _
        simp_rw [Finset.sum_mul, mul_assoc]
        rw [Finset.sum_comm]
        calc ∑ n ∈ Tube j, ∑ m ∈ Box, μ j n * (P_V n m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2)
            = ∑ n ∈ Tube j, μ j n * ∑ m ∈ Box, P_V n m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid (j + 1)) q) ^ 2 :=
              Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
          _ ≤ ∑ n ∈ Tube j, μ j n * ((1 + C_lip / V) * (∑ q : S, ((n q : ℝ) / V - γ (tgrid j) q) ^ 2) + C_var / V ^ 2) :=
              Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hone_step j hj1 n hn) (hμ_nn j n)
          _ = (1 + C_lip / V) * (∑ n ∈ Tube j, μ j n * ∑ q : S, ((n q : ℝ) / V - γ (tgrid j) q) ^ 2) +
                ∑ n ∈ Tube j, μ j n * (C_var / V ^ 2) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
              congr 1
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun n _ => by ring
      have hμ_le1 : ∑ n ∈ Tube j, μ j n ≤ 1 := hμ_le1_all j hj
      have hq_nn : 0 ≤ q_exit j := by dsimp [q_exit]; linarith
      have hq_mul : r_tube ^ 2 * q_exit j ≤ (1 + C_lip / V) * (r_tube ^ 2 * q_exit j) := by
        have : 0 ≤ (C_lip / V) * (r_tube ^ 2 * q_exit j) := by positivity
        linarith
      have hvar_mul : (∑ n ∈ Tube j, μ j n) * (C_var / V ^ 2) ≤ C_var / V ^ 2 := by
        have := mul_le_mul_of_nonneg_right hμ_le1 (show 0 ≤ C_var / V ^ 2 by positivity)
        linarith
      dsimp [E]
      linarith
    · simp only [E_pad, hj1, ↓reduceIte]
      have hEj_nn : 0 ≤ E_pad j := by
        dsimp [E_pad]
        split_ifs with hj
        · have hμ_le1 : ∑ n ∈ Tube j, μ j n ≤ 1 := hμ_le1_all j hj
          have h1 : 0 ≤ ∑ m ∈ Tube j, μ j m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid j) q) ^ 2 :=
            Finset.sum_nonneg fun m _ => mul_nonneg (hμ_nn j m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          have h2 : 0 ≤ r_tube ^ 2 * q_exit j := mul_nonneg (sq_nonneg _) (by dsimp [q_exit]; linarith)
          linarith
        · exact le_rfl
      have : 0 ≤ (1 + C_lip / V) * E_pad j + C_var / V ^ 2 := by positivity
      linarith
  -- 8. Apply the recurrence at `K_steps` to get `E K_steps ≤ r_tube^2 / 2`!
  have hE_K : E K_steps ≤ r_tube ^ 2 / 2 := by
    have hE0_nn : 0 ≤ E_pad 0 := by
      simp only [E_pad, Nat.zero_le, ↓reduceIte, hE0_eq]
      exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hrec := linear_recurrence_le_exp (show 0 ≤ C_lip / V by positivity)
      (show 0 ≤ C_var / V ^ 2 by positivity) E_pad hE0_nn hE_rec K_steps
    simp only [E_pad, le_refl, Nat.zero_le, ↓reduceIte, hE0_eq] at hrec
    have hK_le : (K_steps : ℝ) ≤ T * Λ₀ * V := by
      have := Nat.floor_le (show 0 ≤ T * Λ by positivity)
      rw [hΛ_def] at this; linarith
    have hexp_le : Real.exp (C_lip / V * (K_steps : ℝ)) ≤ E_mult := by
      rw [hE_mult_def]
      refine Real.exp_le_exp.mpr ?_
      have h1 := mul_le_mul_of_nonneg_left hK_le (show 0 ≤ C_lip / V by positivity)
      have heq : C_lip / V * (T * Λ₀ * V) = C_lip * T * Λ₀ := by field_simp [hV.ne']
      linarith
    have hinit_le : E_mult * (∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2) ≤ r_tube ^ 2 / 4 := by
      have hδ_sq : δ_init ^ 2 ≤ r_tube ^ 2 / (4 * E_mult) := by
        have h1 : δ_init ≤ r_tube / (2 * Real.sqrt E_mult) := min_le_right _ _
        have h2 := pow_le_pow_left₀ hδ_init_pos.le h1 2
        rw [div_pow, mul_pow, Real.sq_sqrt hE_mult_pos.le] at h2
        linarith
      calc E_mult * (∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2)
          ≤ E_mult * δ_init ^ 2 := mul_le_mul_of_nonneg_left hn₀ hE_mult_pos.le
        _ ≤ E_mult * (r_tube ^ 2 / (4 * E_mult)) := mul_le_mul_of_nonneg_left hδ_sq hE_mult_pos.le
        _ = r_tube ^ 2 / 4 := by field_simp [hE_mult_pos.ne']
    have hvar_le : E_mult * ((K_steps : ℝ) * (C_var / V ^ 2)) ≤ r_tube ^ 2 / 4 := by
      have h1 : (K_steps : ℝ) * (C_var / V ^ 2) ≤ (T * Λ₀ * C_var + 1) / V := by
        have ha := mul_le_mul_of_nonneg_right hK_le (show 0 ≤ C_var / V ^ 2 by positivity)
        have heq : T * Λ₀ * V * (C_var / V ^ 2) = (T * Λ₀ * C_var) / V := by field_simp [hV.ne']
        have hpos : 0 ≤ 1 / V := by positivity
        linarith [show (T * Λ₀ * C_var + 1) / V = (T * Λ₀ * C_var) / V + 1 / V by ring]
      have hV_bd : 4 * E_mult * (T * Λ₀ * C_var + 1) / r_tube ^ 2 ≤ V :=
        le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))) hV_ge
      have h2 : E_mult * ((T * Λ₀ * C_var + 1) / V) ≤ r_tube ^ 2 / 4 := by
        rw [mul_div_assoc', div_le_iff₀ hV]
        have h3 := mul_le_mul_of_nonneg_left hV_bd (show 0 ≤ r_tube ^ 2 / 4 by positivity)
        have heq : r_tube ^ 2 / 4 * (4 * E_mult * (T * Λ₀ * C_var + 1) / r_tube ^ 2) =
            E_mult * (T * Λ₀ * C_var + 1) := by field_simp [hr_tube_pos.ne']
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left h1 hE_mult_pos.le) h2
    calc E K_steps
        ≤ Real.exp (C_lip / V * (K_steps : ℝ)) *
            (∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2 + (K_steps : ℝ) * (C_var / V ^ 2)) := hrec
      _ ≤ E_mult * (∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2 + (K_steps : ℝ) * (C_var / V ^ 2)) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = E_mult * (∑ q : S, ((n₀ q : ℝ) / V - γ 0 q) ^ 2) +
            E_mult * ((K_steps : ℝ) * (C_var / V ^ 2)) := by ring
      _ ≤ r_tube ^ 2 / 4 + r_tube ^ 2 / 4 := add_le_add hinit_le hvar_le
      _ = r_tube ^ 2 / 2 := by ring
  -- 9. Hence `1 / 2 ≤ ∑ m ∈ Tube K_steps, μ K_steps m`, and `Tube K_steps ⊆ Ball(γ T, r_ball)`!
  have hmass_ge : 1 / 2 ≤ ∑ m ∈ Tube K_steps, μ K_steps m := by
    have hq_le : q_exit K_steps ≤ 1 / 2 := by
      have hterm_nn : 0 ≤ ∑ m ∈ Tube K_steps,
          μ K_steps m * ∑ q : S, ((m q : ℝ) / V - γ (tgrid K_steps) q) ^ 2 :=
        Finset.sum_nonneg fun m _ => mul_nonneg (hμ_nn _ m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      have h1 : r_tube ^ 2 * q_exit K_steps ≤ r_tube ^ 2 / 2 := by dsimp [E] at hE_K; linarith
      have hr2 : 0 < r_tube ^ 2 := sq_pos_of_pos hr_tube_pos
      nlinarith
    dsimp [q_exit] at hq_le
    linarith
  have hTube_in_ball : ∀ m ∈ Tube K_steps, ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 < r_ball ^ 2 := by
    intro m hm
    -- `T - tgrid K_steps ≤ h`, so `|γ T q - γ (tgrid K_steps) q| ≤ h * M_F`
    have htK_le : tgrid K_steps ≤ T := (htgrid_mem K_steps le_rfl).2
    have htK_diff : T - tgrid K_steps ≤ h := by
      have hlt : T * Λ < (K_steps : ℝ) + 1 := Nat.lt_floor_add_one (T * Λ)
      dsimp [tgrid, h]
      have h1 := mul_le_mul_of_nonneg_right hlt.le (show 0 ≤ 1 / Λ by positivity)
      have heq : T * Λ * (1 / Λ) = T := by field_simp [hΛ_pos.ne']
      linarith
    have hγ_close : ∀ q : S, |γ T q - γ (tgrid K_steps) q| ≤ h * M_F := by
      intro q
      have hsub : Set.Icc (tgrid K_steps) T ⊆ Set.Icc 0 T := fun τ hτ =>
        ⟨le_trans (htgrid_mem K_steps le_rfl).1 hτ.1, hτ.2⟩
      have hmvt := mvt_abs_le htK_le (fun τ hτ => (hasDerivAt_pi.mp (hγd τ (hsub hτ))) q)
        (fun τ hτ => hF_bdd_box (γ τ)
          ⟨fun u => (hγ_box τ (hsub hτ) u).1,
           fun u => le_trans (hγ_box τ (hsub hτ) u).2 (by linarith)⟩ q)
      exact hmvt.trans (by nlinarith [hM_F_nn, htK_diff])
    have hsq_m := (Finset.mem_filter.mp hm).2
    have htail_sq : ∑ q : S, (γ (tgrid K_steps) q - γ T q) ^ 2 ≤ r_tube ^ 2 / 4 := by
      have hV_bd : 2 * ((d : ℝ) * M_F + 1) / (Λ₀ * r_tube) ≤ V :=
        le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right 1 _))) hV_ge
      have hhMF : (d : ℝ) * (h * M_F) ^ 2 ≤ r_tube ^ 2 / 4 := by
        by_cases hd0 : d = 0
        · rw [hd0]; simp; positivity
        · have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
          have h1 : h * M_F * (d : ℝ) ≤ r_tube / 2 := by
            rw [hh_def, hΛ_def]
            have h2 : ((d : ℝ) * M_F + 1) / (Λ₀ * V) ≤ r_tube / 2 := by
              rw [div_le_iff₀ (mul_pos hΛ₀_pos hV)]
              have h3 := mul_le_mul_of_nonneg_left hV_bd (show 0 ≤ Λ₀ * r_tube / 2 by positivity)
              have heq : Λ₀ * r_tube / 2 * (2 * ((d : ℝ) * M_F + 1) / (Λ₀ * r_tube)) =
                  (d : ℝ) * M_F + 1 := by field_simp [hΛ₀_pos.ne', hr_tube_pos.ne']
              linarith
            have h3 : 1 / (Λ₀ * V) * M_F * (d : ℝ) ≤ ((d : ℝ) * M_F + 1) / (Λ₀ * V) := by
              rw [show 1 / (Λ₀ * V) * M_F * (d : ℝ) = ((d : ℝ) * M_F) / (Λ₀ * V) by ring]
              exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            linarith
          have h2 : h * M_F ≤ r_tube / 2 := by nlinarith [hh_pos, hM_F_nn]
          calc (d : ℝ) * (h * M_F) ^ 2
              = (h * M_F * (d : ℝ)) * (h * M_F) := by ring
            _ ≤ (r_tube / 2) * (r_tube / 2) := mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = r_tube ^ 2 / 4 := by ring
      calc ∑ q : S, (γ (tgrid K_steps) q - γ T q) ^ 2
          ≤ ∑ _q : S, (h * M_F) ^ 2 := Finset.sum_le_sum fun q _ => by
            rw [← sq_abs, abs_sub_comm]
            exact pow_le_pow_left₀ (abs_nonneg _) (hγ_close q) 2
        _ = (d : ℝ) * (h * M_F) ^ 2 := by rw [Finset.sum_const, Finset.card_univ, hd_def, nsmul_eq_mul]
        _ ≤ r_tube ^ 2 / 4 := hhMF
    have htri : ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 ≤
        2 * (∑ q : S, ((m q : ℝ) / V - γ (tgrid K_steps) q) ^ 2) +
          2 * (∑ q : S, (γ (tgrid K_steps) q - γ T q) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      have hsq : 0 ≤ (((m q : ℝ) / V - γ (tgrid K_steps) q) - (γ (tgrid K_steps) q - γ T q)) ^ 2 :=
        sq_nonneg _
      linarith
    have hr2_le : 3 * r_tube ^ 2 ≤ r_ball ^ 2 := by
      have : r_tube ^ 2 ≤ (r_ball / 2) ^ 2 := pow_le_pow_left₀ hr_tube_pos.le hr_tube_le_rb 2
      nlinarith
    have hr2_pos : 0 < r_tube ^ 2 := sq_pos_of_pos hr_tube_pos
    linarith only [hsq_m, htail_sq, htri, hr2_le, hr2_pos]
  -- 10. Combine `p n₀ * μ K_steps m ≤ p m` over `m ∈ Tube K_steps`!
  have hs_ball : Summable fun m =>
      if ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 < r_ball ^ 2 then p m else 0 :=
    Summable.of_nonneg_of_le (fun m => by split_ifs <;> linarith [hp0 m])
      (fun m => by split_ifs <;> linarith [hp0 m]) hpsum.summable
  calc p n₀ / 2
      = p n₀ * (1 / 2) := by ring
    _ ≤ p n₀ * ∑ m ∈ Tube K_steps, μ K_steps m := mul_le_mul_of_nonneg_left hmass_ge (hp0 n₀)
    _ = ∑ m ∈ Tube K_steps, p n₀ * μ K_steps m := by rw [Finset.mul_sum]
    _ ≤ ∑ m ∈ Tube K_steps, p m := Finset.sum_le_sum fun m hm =>
        hμ_sub_p K_steps m (Finset.mem_filter.mp hm).1
    _ = ∑ m ∈ Tube K_steps,
          if ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 < r_ball ^ 2 then p m else 0 :=
        Finset.sum_congr rfl fun m hm => by simp [hTube_in_ball m hm]
    _ ≤ ∑' m, if ∑ q : S, ((m q : ℝ) / V - γ T q) ^ 2 < r_ball ^ 2 then p m else 0 :=
        hs_ball.sum_le_tsum (Tube K_steps) fun m _ => by split_ifs <;> linarith [hp0 m]

end CRNT.Network.StationaryPermanence
