import CRNT.Stochastic.StationaryPermanence.ResetRows
import CRNT.Stochastic.StationaryPermanence.DescentWord

/-!
# Exponential stationary upper tails from ResetRows and DescentWord (Steps F + G)

Milestone 6 (Part 1) of `docs/stochastic-permanence-plan.md`:

Assuming `ResetRowsHypothesis N κ` (Step E) and combining it with `exists_uniform_descent_word`
(Step G) and `robust_cap` / `saturated_cap` (Step F), this module proves **uniform exponential
upper tails** for **every** weakly reversible mass-action network `N` and every discounted-balance
probability `p` (`0 ≤ α ≤ 1`, including pure CME stationarity `α = 0`) supported on the
communicating class of `o V`:

* `level_bound_of_resetRows`: there exist `M_hi ≥ 1`, `V_hi ≥ 1` such that for all `V ≥ V_hi`,
  all `0 ≤ α ≤ 1`, every discounted-balanced probability `p` on the class of `o V`, and every
  count `n` with `M_hi * V ≤ (totalMass n : ℝ)`,
  `p n ≤ Real.exp (-(totalMass n : ℝ))`.
* `upper_tail_of_resetRows`: summing over levels gives, for every `M ≥ M_hi`,
  `∑' n, (if M * V < (totalMass n : ℝ) then p n else 0) ≤ 2 * Real.exp (-(M / 2) * V)`,
  uniformly in `0 ≤ α ≤ 1`.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### Helper lemmas for word-step point balance and particle-deletion chains -/

/-- Number of counts in `S → ℕ` with `totalMass n ≤ N_tot` is at most `(N_tot + 1) ^ |S|`. -/
private theorem card_totalMass_le (N_tot : ℕ) :
    ((Fintype.piFinset fun _ : S => Finset.range (N_tot + 1)).filter
      fun n => totalMass n ≤ N_tot).card ≤ (N_tot + 1) ^ Fintype.card S := by
  calc ((Fintype.piFinset fun _ : S => Finset.range (N_tot + 1)).filter
        fun n => totalMass n ≤ N_tot).card
      ≤ (Fintype.piFinset fun _ : S => Finset.range (N_tot + 1)).card :=
        Finset.card_filter_le _ _
    _ = (N_tot + 1) ^ Fintype.card S := by
        simp [Fintype.card_piFinset, Finset.card_range, Finset.prod_const]

/-- Clean induction for deleting `m` particles from a single coordinate `q`, keeping `n q ≥ low`. -/
private theorem E_delete_coord_le {E : (S → ℕ) → ℝ} {N_tot : ℕ} {base low : ℝ}
    (_hE_pos : ∀ n, 0 < E n) (hbase_nn : 0 ≤ base)
    (hdel : ∀ (n : S → ℕ) (q : S), totalMass n ≤ N_tot → low ≤ (n q : ℝ) → 1 ≤ n q →
      E (Function.update n q (n q - 1)) ≤ base * E n)
    (n : S → ℕ) (q : S) (m : ℕ) (hN : totalMass n ≤ N_tot)
    (hlow : low ≤ ((n q - m : ℕ) : ℝ)) (hm_le : m ≤ n q) :
    E (Function.update n q (n q - m)) ≤ base ^ m * E n := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm_le' : m ≤ n q := Nat.le_of_succ_le hm_le
      have hlow' : low ≤ ((n q - m : ℕ) : ℝ) := by
        have : n q - (m + 1) ≤ n q - m := by omega
        exact le_trans hlow (by exact_mod_cast this)
      have hprev := ih hlow' hm_le'
      set n' := Function.update n q (n q - m) with hn'_def
      have hn'_mass : totalMass n' ≤ N_tot := by
        refine le_trans ?_ hN
        unfold totalMass
        refine Finset.sum_le_sum fun s _ => ?_
        dsimp [n']
        by_cases hs : s = q
        · subst hs; simp
        · simp [hs]
      have hn'_q : n' q = n q - m := by simp [n']
      have hn'_ge1 : 1 ≤ n' q := by rw [hn'_q]; omega
      have hn'_low : low ≤ (n' q : ℝ) := by rw [hn'_q]; exact hlow'
      have hupd : Function.update n' q (n' q - 1) = Function.update n q (n q - (m + 1)) := by
        funext s
        by_cases hs : s = q
        · subst hs; simp [n']; omega
        · simp [n', hs]
      have h1 := hdel n' q hn'_mass hn'_low hn'_ge1
      rw [hupd] at h1
      rw [pow_succ']
      calc E (Function.update n q (n q - (m + 1)))
          ≤ base * E n' := h1
        _ ≤ base * (base ^ m * E n) := mul_le_mul_of_nonneg_left hprev hbase_nn
        _ = base * base ^ m * E n := by ring

/-- Deleting a vector `u : S → ℕ` coordinate by coordinate from `x`. -/
private theorem E_delete_all_le {E : (S → ℕ) → ℝ} {N_tot : ℕ} {base low : ℝ}
    (hE_pos : ∀ n, 0 < E n) (hbase_nn : 0 ≤ base)
    (hdel : ∀ (n : S → ℕ) (q : S), totalMass n ≤ N_tot → low ≤ (n q : ℝ) → 1 ≤ n q →
      E (Function.update n q (n q - 1)) ≤ base * E n)
    (x u : S → ℕ) (hN : totalMass x ≤ N_tot)
    (hu_le : ∀ q, u q ≤ x q)
    (hu_low : ∀ q, 0 < u q → low ≤ ((x q - u q : ℕ) : ℝ)) :
    E (fun q => x q - u q) ≤ base ^ (totalMass u) * E x := by
  -- Induct on a Finset `T : Finset S` of coordinates deleted so far
  have hgen : ∀ T : Finset S,
      E (fun q => if q ∈ T then x q - u q else x q) ≤
        base ^ (∑ q ∈ T, u q) * E x := by
    intro T
    induction T using Finset.induction with
    | empty => simp
    | @insert q T hq ih =>
        set cur : S → ℕ := fun s => if s ∈ T then x s - u s else x s with hcur_def
        have hcur_mass : totalMass cur ≤ N_tot := by
          refine le_trans ?_ hN
          unfold totalMass
          refine Finset.sum_le_sum fun s _ => ?_
          dsimp [cur]; split_ifs <;> omega
        have hcur_q : cur q = x q := by simp [cur, hq]
        have hupd : Function.update cur q (cur q - u q) =
            fun s => if s ∈ insert q T then x s - u s else x s := by
          funext s
          by_cases hs : s = q
          · subst hs; simp [cur, hq]
          · simp [cur, hs]
        rw [Finset.sum_insert hq, pow_add, ← hupd]
        by_cases huq : u q = 0
        · have heq : Function.update cur q (cur q - u q) = cur := by
            funext s; by_cases hs : s = q <;> simp [hs, huq]
          rw [heq, huq, pow_zero, one_mul]; exact ih
        · have hstep := E_delete_coord_le hE_pos hbase_nn hdel cur q (u q) hcur_mass
            (by rw [hcur_q]; exact hu_low q (Nat.pos_of_ne_zero huq))
            (by rw [hcur_q]; exact hu_le q)
          calc E (Function.update cur q (cur q - u q))
              ≤ base ^ (u q) * E cur := hstep
            _ ≤ base ^ (u q) * (base ^ (∑ s ∈ T, u s) * E x) :=
                mul_le_mul_of_nonneg_left ih (pow_nonneg hbase_nn _)
            _ = base ^ (u q) * base ^ (∑ s ∈ T, u s) * E x := by ring
  simpa [totalMass] using hgen Finset.univ

/-- Telescoping variation along a fireable word `w`: if `F` drops by `Δ = F x - F (applyWordAll w x)`
along `w`, and along every intermediate step `z_i` we have `p z_i ≥ p x / B ^ i` and
`λ_{r_i}(z_i) ≥ lam_lo`, then there exists an intermediate state `z` with
`p z * (∑ r, λ_r(z) * |F (fireCount z r) - F z|) ≥ (p x * lam_lo * Δ) / (w.length * B ^ w.length)`! -/
private theorem exists_large_variation_step (N : Network S) (κ : N.RateConstants)
    {o : S → ℕ} {α : ℝ} {p : (S → ℕ) → ℝ} (hα : 0 ≤ α)
    (hb : IsDiscountedBalanced N κ o α p)
    (F : (S → ℕ) → ℝ) (lam_lo exit_hi : ℝ) (hlam_lo : 0 < lam_lo) (hexit_hi : 0 < exit_hi)
    (hB_ge1 : 1 ≤ exit_hi / lam_lo)
    (w : List N.R) (x : S → ℕ) (hfw : FireableAll N w x)
    (hrates : ∀ (pre : List N.R) (r : N.R) (suf : List N.R),
      w = pre ++ r :: suf →
      let z := applyWordAll N pre x
      lam_lo ≤ N.stochasticMassActionRate κ z r ∧
      N.exitRate κ (N.fireCount z r) + α ≤ exit_hi) :
    ∃ z : S → ℕ,
      (F x - F (applyWordAll N w x)) * (p x * lam_lo) ≤
        ((w.length : ℝ) * (exit_hi / lam_lo) ^ w.length) *
          (p z * ∑ r : N.R, N.stochasticMassActionRate κ z r * |F (N.fireCount z r) - F z|) := by
  -- Prove by induction on `w`!
  set B := exit_hi / lam_lo with hB_def
  have hB_pos : 0 < B := div_pos hexit_hi hlam_lo
  induction w generalizing x with
  | nil =>
      refine ⟨x, ?_⟩
      simp [applyWordAll]
  | cons r suf ih =>
      rcases hfw with ⟨hen, hfw_suf⟩
      have hfirst := hrates [] r suf rfl
      dsimp only [applyWordAll] at hfirst
      have hef := edge_flow_le_discounted N κ hα hb hen
      -- `p x ≤ p (fireCount x r) * B`
      have hpx_le : p x ≤ p (N.fireCount x r) * B := by
        have h1 : p x * lam_lo ≤ p (N.fireCount x r) * exit_hi := by
          calc p x * lam_lo ≤ p x * N.stochasticMassActionRate κ x r :=
                mul_le_mul_of_nonneg_left hfirst.1 (hb.1 x)
            _ ≤ p (N.fireCount x r) * (N.exitRate κ (N.fireCount x r) + α) := hef
            _ ≤ p (N.fireCount x r) * exit_hi :=
                mul_le_mul_of_nonneg_left hfirst.2 (hb.1 _)
        rw [hB_def, ← mul_div_assoc, le_div_iff₀ hlam_lo]
        exact h1
      -- Apply IH to `suf` starting from `N.fireCount x r`
      have hrates_suf : ∀ (pre : List N.R) (r' : N.R) (suf' : List N.R),
          suf = pre ++ r' :: suf' →
          let z := applyWordAll N pre (N.fireCount x r)
          lam_lo ≤ N.stochasticMassActionRate κ z r' ∧
          N.exitRate κ (N.fireCount z r') + α ≤ exit_hi := by
        intro pre r' suf' hsuf
        have h := hrates (r :: pre) r' suf' (by simp [hsuf])
        simpa [applyWordAll] using h
      obtain ⟨z_suf, hz_suf⟩ := ih (N.fireCount x r) hfw_suf hrates_suf
      -- Compare `G x` vs `G z_suf`: pick the one with larger `p z * G z`!
      let G : (S → ℕ) → ℝ := fun z =>
        ∑ s : N.R, N.stochasticMassActionRate κ z s * |F (N.fireCount z s) - F z|
      have hG_nn : ∀ z, 0 ≤ p z * G z := fun z =>
        mul_nonneg (hb.1 z) (Finset.sum_nonneg fun s _ =>
          mul_nonneg (N.stochasticMassActionRate_nonneg κ z s) (abs_nonneg _))
      have hstep0 : (F x - F (N.fireCount x r)) * (p x * lam_lo) ≤ p x * G x := by
        have h1 : |F (N.fireCount x r) - F x| * lam_lo ≤ G x := by
          have hterm : lam_lo * |F (N.fireCount x r) - F x| ≤
              N.stochasticMassActionRate κ x r * |F (N.fireCount x r) - F x| :=
            mul_le_mul_of_nonneg_right hfirst.1 (abs_nonneg _)
          have hsingle : N.stochasticMassActionRate κ x r * |F (N.fireCount x r) - F x| ≤ G x :=
            Finset.single_le_sum (f := fun s => N.stochasticMassActionRate κ x s * |F (N.fireCount x s) - F x|)
              (fun s _ => mul_nonneg (N.stochasticMassActionRate_nonneg κ x s) (abs_nonneg _))
              (Finset.mem_univ r)
          linarith
        have h2 : F x - F (N.fireCount x r) ≤ |F (N.fireCount x r) - F x| := by
          rw [abs_sub_comm]; exact le_abs_self _
        calc (F x - F (N.fireCount x r)) * (p x * lam_lo)
            ≤ |F (N.fireCount x r) - F x| * (p x * lam_lo) :=
              mul_le_mul_of_nonneg_right h2 (mul_nonneg (hb.1 x) hlam_lo.le)
          _ = p x * (|F (N.fireCount x r) - F x| * lam_lo) := by ring
          _ ≤ p x * G x := mul_le_mul_of_nonneg_left h1 (hb.1 x)
      have hstep_suf : (F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) * (p x * lam_lo) ≤
          ((suf.length : ℝ) * B ^ (suf.length + 1)) * (p z_suf * G z_suf) := by
        by_cases hneg : F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r)) ≤ 0
        · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hneg (mul_nonneg (hb.1 x) hlam_lo.le))
            (mul_nonneg (by positivity) (hG_nn z_suf))
        · push Not at hneg
          calc (F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) * (p x * lam_lo)
              ≤ (F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) *
                  ((p (N.fireCount x r) * B) * lam_lo) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpx_le hlam_lo.le) hneg.le
            _ = B * ((F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) *
                  (p (N.fireCount x r) * lam_lo)) := by ring
            _ ≤ B * (((suf.length : ℝ) * B ^ suf.length) * (p z_suf * G z_suf)) :=
                mul_le_mul_of_nonneg_left hz_suf hB_pos.le
            _ = ((suf.length : ℝ) * B ^ (suf.length + 1)) * (p z_suf * G z_suf) := by
                rw [pow_succ']; ring
      have hB_pow_ge1 : 1 ≤ B ^ (suf.length + 1) := one_le_pow₀ hB_ge1
      have htele : F x - F (applyWordAll N (r :: suf) x) =
          (F x - F (N.fireCount x r)) +
            (F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) := by
        simp only [applyWordAll]; ring
      rw [htele, add_mul, List.length_cons]
      by_cases hcmp : p x * G x ≤ p z_suf * G z_suf
      · refine ⟨z_suf, ?_⟩
        have h0' : (F x - F (N.fireCount x r)) * (p x * lam_lo) ≤
            B ^ (suf.length + 1) * (p z_suf * G z_suf) := by
          calc (F x - F (N.fireCount x r)) * (p x * lam_lo)
              ≤ p x * G x := hstep0
            _ ≤ p z_suf * G z_suf := hcmp
            _ = 1 * (p z_suf * G z_suf) := (one_mul _).symm
            _ ≤ B ^ (suf.length + 1) * (p z_suf * G z_suf) :=
                mul_le_mul_of_nonneg_right hB_pow_ge1 (hG_nn z_suf)
        push_cast
        linarith
      · push Not at hcmp
        refine ⟨x, ?_⟩
        have h0' : (F x - F (N.fireCount x r)) * (p x * lam_lo) ≤
            B ^ (suf.length + 1) * (p x * G x) :=
          le_trans hstep0 (by
            have := mul_le_mul_of_nonneg_right hB_pow_ge1 (hG_nn x)
            linarith)
        have hsuf' : (F (N.fireCount x r) - F (applyWordAll N suf (N.fireCount x r))) * (p x * lam_lo) ≤
            ((suf.length : ℝ) * B ^ (suf.length + 1)) * (p x * G x) :=
          le_trans hstep_suf (mul_le_mul_of_nonneg_left hcmp.le (by positivity))
        push_cast
        linarith

/-- Growth lemma: `((log x)^2) / √x → 0` as `x → ∞`, so `C * (log x)^2 ≤ √x` eventually. -/
private theorem eventually_log_sq_le_sqrt (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C * (Real.log x) ^ 2 ≤ Real.sqrt x := by
  -- Use `log x ≤ 8 * x^(1/8)` (from `log (x^(1/8)) ≤ x^(1/8)`), so `(log x)^2 ≤ 64 * x^(1/4)`,
  -- and `x^(1/4) / √x = x^(-1/4) → 0`!
  have hbound : ∀ x : ℝ, 1 ≤ x → Real.log x ≤ 8 * Real.sqrt (Real.sqrt (Real.sqrt x)) := by
    intro x hx
    have hpos : 0 < x := by linarith
    have hs1 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hpos
    have hs2 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr hs1
    have hs3 : 0 < Real.sqrt (Real.sqrt (Real.sqrt x)) := Real.sqrt_pos.mpr hs2
    have hlog : Real.log x = 8 * Real.log (Real.sqrt (Real.sqrt (Real.sqrt x))) := by
      rw [Real.log_sqrt hs2.le, Real.log_sqrt hs1.le, Real.log_sqrt hpos.le]; ring
    rw [hlog]
    have := Real.log_le_sub_one_of_pos hs3
    linarith
  set M_x : ℝ := max 1 ((max 1 C * 64) ^ 4) with hMx_def
  filter_upwards [eventually_ge_atTop M_x] with x hx
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl := hbound x hx1
  have hlsq : (Real.log x) ^ 2 ≤ 64 * Real.sqrt (Real.sqrt x) := by
    have h1 := pow_le_pow_left₀ hlog_nn hl 2
    have hsq : (8 * Real.sqrt (Real.sqrt (Real.sqrt x))) ^ 2 = 64 * Real.sqrt (Real.sqrt x) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; ring
    linarith
  have hC1 : C ≤ max 1 C := le_max_right _ _
  have hCpos : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hx_ge : (max 1 C * 64) ^ 4 ≤ x := le_trans (le_max_right _ _) hx
  have hsqrt4 : max 1 C * 64 ≤ Real.sqrt (Real.sqrt x) := by
    have h1 : (max 1 C * 64) ^ 2 ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (max 1 C * 64) ^ 2)]
      refine Real.sqrt_le_sqrt ?_
      have heq : ((max 1 C * 64) ^ 2) ^ 2 = (max 1 C * 64) ^ 4 := by ring
      linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ max 1 C * 64)]
    exact Real.sqrt_le_sqrt h1
  calc C * (Real.log x) ^ 2
      ≤ max 1 C * (64 * Real.sqrt (Real.sqrt x)) :=
        mul_le_mul hC1 hlsq (sq_nonneg _) hCpos.le
    _ = (max 1 C * 64) * Real.sqrt (Real.sqrt x) := by ring
    _ ≤ Real.sqrt (Real.sqrt x) * Real.sqrt (Real.sqrt x) :=
        mul_le_mul_of_nonneg_right hsqrt4 (Real.sqrt_nonneg _)
    _ = Real.sqrt x := Real.mul_self_sqrt (Real.sqrt_nonneg x)

/-- Any prefix `pre` of `(List.replicate k w).flatten` splits into `j` full repetitions of `w`
followed by a prefix `pre'` of `w` (with `pre'.length ≤ w.length`). -/
private theorem prefix_replicate_flatten {α : Type} (w : List α) :
    ∀ (k : ℕ) (pre suf : List α), (List.replicate k w).flatten = pre ++ suf →
      ∃ (j : ℕ) (pre' : List α), j ≤ k ∧ pre'.length ≤ w.length ∧
        pre = (List.replicate j w).flatten ++ pre' := by
  intro k
  induction k with
  | zero =>
      intro pre suf h
      simp only [List.replicate_zero, List.flatten_nil] at h
      have hp : pre = [] := (List.append_eq_nil_iff.mp h.symm).1
      exact ⟨0, [], le_rfl, Nat.zero_le _, by simp [hp]⟩
  | succ k ih =>
      intro pre suf h
      rw [List.replicate_succ, List.flatten_cons] at h
      by_cases hlen : pre.length ≤ w.length
      · exact ⟨0, pre, Nat.zero_le _, hlen, by simp⟩
      · push Not at hlen
        have hdrop : pre = w ++ pre.drop w.length := by
          have htake : pre.take w.length = w := by
            have := congrArg (List.take w.length) h
            rw [List.take_left, List.take_append_of_le_length hlen.le] at this
            exact this.symm
          have h1 := (List.take_append_drop w.length pre).symm
          rwa [htake] at h1
        rw [hdrop, List.append_assoc] at h
        have htail : (List.replicate k w).flatten = pre.drop w.length ++ suf :=
          List.append_cancel_left h
        obtain ⟨j, pre', hjk, hpre'len, hpre'eq⟩ := ih (pre.drop w.length) suf htail
        refine ⟨j + 1, pre', Nat.succ_le_succ hjk, hpre'len, ?_⟩
        rw [List.replicate_succ, List.flatten_cons, List.append_assoc, ← hpre'eq, ← hdrop]

/-- Pure real-algebra step: from the cancellation bound `exp(√N) ≤ (2 L / (ρ λ_lo)) * (B/λ_lo)^L * (P_N V (|U|+1))`,
deduce `√N < C_big_log * (log N)^2`. Extracted as a standalone lemma to keep `level_bound_of_resetRows` fast. -/
private lemma log_cancel_lt_C_big_log_sq
    {N_r V ρ κ_min C_exit C_poly K_rep lam_lo exit_hi' P_N U_card : ℝ}
    {w_len_nat L_desc deg_poly d q_max deg_all : ℕ}
    (hN_ge2 : 2 ≤ N_r) (hlogN_ge1 : 1 ≤ Real.log N_r) (hlogN1_le_N : Real.log (N_r + 1) ≤ N_r / 8)
    (hV_pos : 0 < V) (hV_le : V ≤ N_r + 1)
    (hρ_pos : 0 < ρ) (hκ_min_pos : 0 < κ_min) (hC_exit_ge1 : 1 ≤ C_exit)
    (hC_poly1 : 1 ≤ C_poly) (hK_rep_ge2 : 2 ≤ K_rep)
    (hlam_lo_def : lam_lo = κ_min / (N_r + 1) ^ q_max)
    (hexit_hi'_def : exit_hi' = max lam_lo (C_exit * (2 * N_r + 1) ^ (q_max + 1) + 1))
    (hPN_def : P_N = C_poly * (N_r + 1) ^ deg_poly)
    (hU_card_nn : 0 ≤ U_card) (hU_card_le : U_card + 1 ≤ 2 * (N_r + 1) ^ d)
    (hw_len_pos : 1 ≤ w_len_nat) (hwall_le : (w_len_nat : ℝ) ≤ (L_desc : ℝ) * (K_rep * Real.log N_r + 1))
    (hdeg_all_def : deg_all = deg_poly + d + 2 * q_max + 4)
    (hcancel : Real.exp (Real.sqrt N_r) ≤
      (2 * (w_len_nat : ℝ) / (ρ * lam_lo)) *
        (exit_hi' / lam_lo) ^ w_len_nat * (P_N * V * (U_card + 1))) :
    Real.sqrt N_r <
      (10 * (Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) +
        Real.log (2 * C_poly) +
        Real.log (2 * max 1 (C_exit / κ_min) + 2) +
        (deg_all : ℝ) + 4) * ((L_desc : ℝ) * K_rep + 4) + 20) * (Real.log N_r) ^ 2 := by
  have hN_pos : 0 < N_r := by linarith
  have hlam_lo_pos : 0 < lam_lo := by rw [hlam_lo_def]; positivity
  have hexit_hi'_pos : 0 < exit_hi' := by rw [hexit_hi'_def]; exact lt_of_lt_of_le hlam_lo_pos (le_max_left _ _)
  have hB'_ge1 : 1 ≤ exit_hi' / lam_lo := (one_le_div hlam_lo_pos).mpr (by rw [hexit_hi'_def]; exact le_max_left _ _)
  have hPN_pos : 0 < P_N := by rw [hPN_def]; positivity
  have hlog_le := Real.log_le_log (Real.exp_pos _) hcancel
  rw [Real.log_exp] at hlog_le
  have hB'_le : exit_hi' / lam_lo ≤
      (2 * max 1 (C_exit / κ_min) + 2) * (2 * N_r + 1) ^ (2 * q_max + 1) := by
    rw [hexit_hi'_def]
    rcases max_choice lam_lo (C_exit * (2 * N_r + 1) ^ (q_max + 1) + 1) with hmx | hmx
    · rw [hmx, div_self hlam_lo_pos.ne']
      have h1 : (1 : ℝ) ≤ 2 * max 1 (C_exit / κ_min) + 2 := by
        linarith [le_max_left (1 : ℝ) (C_exit / κ_min)]
      have h2 : (1 : ℝ) ≤ (2 * N_r + 1) ^ (2 * q_max + 1) := one_le_pow₀ (by linarith)
      exact one_le_mul_of_one_le_of_one_le h1 h2
    · rw [hmx, hlam_lo_def]
      have hN1_le : (N_r + 1) ^ q_max ≤ (2 * N_r + 1) ^ q_max :=
        pow_le_pow_left₀ (by linarith) (by linarith) q_max
      have h2q : (2 * N_r + 1) ^ (q_max + 1) * (2 * N_r + 1) ^ q_max =
          (2 * N_r + 1) ^ (2 * q_max + 1) := by rw [← pow_add]; congr 1; omega
      have hge1 : (1 : ℝ) ≤ (2 * N_r + 1) ^ (q_max + 1) := one_le_pow₀ (by linarith)
      have h1 : (C_exit * (2 * N_r + 1) ^ (q_max + 1) + 1) / (κ_min / (N_r + 1) ^ q_max) ≤
          ((C_exit / κ_min) + 1 / κ_min) * (2 * N_r + 1) ^ (2 * q_max + 1) := by
        rw [div_div_eq_mul_div, div_le_iff₀ hκ_min_pos]
        have hC_sum : ((C_exit / κ_min) + 1 / κ_min) * κ_min = C_exit + 1 := by
          rw [add_mul, div_mul_cancel₀ _ hκ_min_pos.ne', div_mul_cancel₀ _ hκ_min_pos.ne']
        calc (C_exit * (2 * N_r + 1) ^ (q_max + 1) + 1) * (N_r + 1) ^ q_max
            ≤ (C_exit + 1) * (2 * N_r + 1) ^ (q_max + 1) * (2 * N_r + 1) ^ q_max := by
              refine mul_le_mul ?_ hN1_le (by positivity) (by positivity)
              linarith only [hge1]
          _ = (C_exit + 1) * (2 * N_r + 1) ^ (2 * q_max + 1) := by rw [mul_assoc, h2q]
          _ = ((C_exit / κ_min) + 1 / κ_min) * (2 * N_r + 1) ^ (2 * q_max + 1) * κ_min := by
              rw [mul_right_comm, hC_sum]
      refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      have h1_le : 1 / κ_min ≤ C_exit / κ_min := div_le_div_of_nonneg_right hC_exit_ge1 hκ_min_pos.le
      linarith [le_max_right (1 : ℝ) (C_exit / κ_min)]
  have hlog_2N1 : Real.log (2 * N_r + 1) ≤ 3 * Real.log N_r := by
    have hsq : 4 ≤ N_r ^ 2 := by nlinarith
    have hcub : 2 * N_r + 1 ≤ N_r ^ 3 := by nlinarith
    calc Real.log (2 * N_r + 1) ≤ Real.log (N_r ^ 3) := Real.log_le_log (by linarith) hcub
      _ = 3 * Real.log N_r := by rw [Real.log_pow]; ring
  have hlog_N1 : Real.log (N_r + 1) ≤ 3 * Real.log N_r :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) hlog_2N1
  have hlog_B' : Real.log (exit_hi' / lam_lo) ≤
      Real.log (2 * max 1 (C_exit / κ_min) + 2) + (2 * q_max + 1 : ℝ) * (3 * Real.log N_r) := by
    have h1 := Real.log_le_log (div_pos hexit_hi'_pos hlam_lo_pos) hB'_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : ((2 * q_max + 1 : ℕ) : ℝ) * Real.log (2 * N_r + 1) ≤
        (2 * q_max + 1 : ℝ) * (3 * Real.log N_r) := by
      push_cast; exact mul_le_mul_of_nonneg_left hlog_2N1 (by positivity)
    linarith
  have hlog_pref : Real.log (2 * (w_len_nat : ℝ) / (ρ * lam_lo)) ≤
      Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) +
        (q_max + 1 : ℝ) * (3 * Real.log N_r) := by
    have hpref_le : 2 * (w_len_nat : ℝ) / (ρ * lam_lo) ≤
        (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) * (N_r + 1) ^ (q_max + 1) := by
      have h1 : 2 * (w_len_nat : ℝ) / (ρ * lam_lo) =
          (2 * (w_len_nat : ℝ) / (ρ * κ_min)) * (N_r + 1) ^ q_max := by
        rw [hlam_lo_def, mul_div_assoc', div_div_eq_mul_div]; ring
      rw [h1, pow_succ', ← mul_assoc]
      have h2 : 2 * (w_len_nat : ℝ) / (ρ * κ_min) ≤
          (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) * (N_r + 1) := by
        have hkl1 : K_rep * Real.log N_r + 1 ≤ 2 * K_rep * Real.log N_r := by
          have := mul_le_mul_of_nonneg_left hlogN_ge1 (show (0 : ℝ) ≤ K_rep by linarith only [hK_rep_ge2])
          linarith only [this, hK_rep_ge2]
        have hkl2 := mul_le_mul_of_nonneg_left hkl1 (Nat.cast_nonneg (α := ℝ) L_desc)
        have hkl : 2 * (w_len_nat : ℝ) ≤ 4 * (L_desc : ℝ) * K_rep * Real.log N_r := by linarith only [hwall_le, hkl2]
        have hlog_half : Real.log N_r ≤ (N_r + 1) / 2 := by
          have hle : Real.log N_r ≤ Real.log (N_r + 1) := Real.log_le_log hN_pos (by linarith)
          linarith only [hle, hlogN1_le_N, hN_pos]
        have h3 : 2 * (w_len_nat : ℝ) ≤ (2 * (L_desc : ℝ) * K_rep) * (N_r + 1) := by
          have := mul_le_mul_of_nonneg_left hlog_half (show 0 ≤ 4 * (L_desc : ℝ) * K_rep by positivity)
          linarith only [hkl, this]
        have h4 := div_le_div_of_nonneg_right h3 (mul_pos hρ_pos hκ_min_pos).le
        have h4' : 2 * (w_len_nat : ℝ) / (ρ * κ_min) ≤
            2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) * (N_r + 1) := by
          calc 2 * (w_len_nat : ℝ) / (ρ * κ_min)
              ≤ 2 * (L_desc : ℝ) * K_rep * (N_r + 1) / (ρ * κ_min) := h4
            _ = 2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) * (N_r + 1) := by ring
        rw [add_mul]
        have h4n : 0 ≤ 4 * (N_r + 1) := by positivity
        linarith only [h4', h4n]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h1 := Real.log_le_log (by positivity) hpref_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h1
    have h2 : ((q_max + 1 : ℕ) : ℝ) * Real.log (N_r + 1) ≤
        (q_max + 1 : ℝ) * (3 * Real.log N_r) := by
      push_cast; exact mul_le_mul_of_nonneg_left hlog_N1 (by positivity)
    linarith
  have hlog_tail : Real.log (P_N * V * (U_card + 1)) ≤
      Real.log (2 * C_poly) + (deg_poly + d + 1 : ℝ) * (3 * Real.log N_r) := by
    have hprod_le : P_N * V * (U_card + 1) ≤
        (2 * C_poly) * (N_r + 1) ^ (deg_poly + d + 1) := by
      rw [hPN_def, pow_add, pow_add, pow_one]
      calc C_poly * (N_r + 1) ^ deg_poly * V * (U_card + 1)
          ≤ C_poly * (N_r + 1) ^ deg_poly * (N_r + 1) * (2 * (N_r + 1) ^ d) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hV_le (by positivity)) hU_card_le (by positivity) (by positivity)
        _ = (2 * C_poly) * ((N_r + 1) ^ deg_poly * (N_r + 1) ^ d * (N_r + 1)) := by ring
    have h1 := Real.log_le_log (by positivity) hprod_le
    rw [Real.log_mul (show 2 * C_poly ≠ 0 by positivity) (by positivity), Real.log_pow] at h1
    have h2 : ((deg_poly + d + 1 : ℕ) : ℝ) * Real.log (N_r + 1) ≤
        (deg_poly + d + 1 : ℝ) * (3 * Real.log N_r) := by
      push_cast; exact mul_le_mul_of_nonneg_left hlog_N1 (by positivity)
    linarith
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_le
  have hw_log_bound : (w_len_nat : ℝ) ≤ 2 * ((L_desc : ℝ) * K_rep + 4) * Real.log N_r := by
    have hL_le : (L_desc : ℝ) ≤ (L_desc : ℝ) * K_rep := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K_rep by linarith only [hK_rep_ge2]) (Nat.cast_nonneg (α := ℝ) L_desc)
      linarith only [this]
    have h1 : (L_desc : ℝ) * (K_rep * Real.log N_r + 1) ≤
        (L_desc : ℝ) * (K_rep * Real.log N_r) + (L_desc : ℝ) * Real.log N_r := by
      have := mul_le_mul_of_nonneg_left hlogN_ge1 (Nat.cast_nonneg (α := ℝ) L_desc)
      linarith only [this]
    have h2 : (L_desc : ℝ) * K_rep * Real.log N_r + (L_desc : ℝ) * Real.log N_r ≤
        2 * ((L_desc : ℝ) * K_rep + 4) * Real.log N_r := by
      have := mul_le_mul_of_nonneg_right hL_le (show 0 ≤ Real.log N_r by linarith only [hlogN_ge1])
      linarith only [this, hlogN_ge1]
    linarith only [hwall_le, h1, h2]
  have hlog_B'_nn : 0 ≤ Real.log (exit_hi' / lam_lo) := Real.log_nonneg hB'_ge1
  have hterm_B : (w_len_nat : ℝ) * Real.log (exit_hi' / lam_lo) ≤
      (2 * ((L_desc : ℝ) * K_rep + 4) * Real.log N_r) *
        (Real.log (2 * max 1 (C_exit / κ_min) + 2) + (2 * q_max + 1 : ℝ) * (3 * Real.log N_r)) :=
    mul_le_mul hw_log_bound hlog_B' hlog_B'_nn (by positivity)
  have hq1_le : (q_max + 1 : ℝ) ≤ (deg_all : ℝ) := by rw [hdeg_all_def]; push_cast; linarith
  have hq2_le : (deg_poly + d + 1 : ℝ) ≤ (deg_all : ℝ) := by rw [hdeg_all_def]; push_cast; linarith
  have hq3_le : (2 * q_max + 1 : ℝ) ≤ (deg_all : ℝ) := by rw [hdeg_all_def]; push_cast; linarith
  have hlog1_pos : 0 ≤ Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) := by
    refine Real.log_nonneg ?_
    have : 0 ≤ 2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) := by positivity
    linarith
  have hlog2_pos : 0 ≤ Real.log (2 * C_poly) := Real.log_nonneg (by linarith)
  have hlog3_pos : 0 ≤ Real.log (2 * max 1 (C_exit / κ_min) + 2) :=
    Real.log_nonneg (by linarith [le_max_left (1 : ℝ) (C_exit / κ_min)])
  have hlogN_sq : Real.log N_r ≤ (Real.log N_r) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hlogN_ge1 (show 0 ≤ Real.log N_r by linarith only [hlogN_ge1])
    linarith only [this]
  have h1_le_sq : (1 : ℝ) ≤ (Real.log N_r) ^ 2 := le_trans hlogN_ge1 hlogN_sq
  have hL_ge4 : (4 : ℝ) ≤ (L_desc : ℝ) * K_rep + 4 := le_add_of_nonneg_left (by positivity)
  set L_fac : ℝ := (L_desc : ℝ) * K_rep + 4
  set B_sum : ℝ := Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) +
    Real.log (2 * C_poly) + Real.log (2 * max 1 (C_exit / κ_min) + 2) + (deg_all : ℝ) + 4
  have hB_sum_nn : 0 ≤ B_sum := by positivity
  have hpref_sq : Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) +
      (q_max + 1 : ℝ) * (3 * Real.log N_r) ≤ 3 * B_sum * (Real.log N_r) ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left h1_le_sq hlog1_pos
    have hb' := mul_le_mul_of_nonneg_left hlogN_sq (show 0 ≤ (q_max + 1 : ℝ) * 3 by positivity)
    have hc := mul_le_mul_of_nonneg_right hq1_le (show 0 ≤ 3 * (Real.log N_r) ^ 2 by positivity)
    have hd : Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) * (Real.log N_r) ^ 2 +
        (deg_all : ℝ) * (3 * (Real.log N_r) ^ 2) ≤ 3 * B_sum * (Real.log N_r) ^ 2 := by
      have : Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) + 3 * (deg_all : ℝ) ≤ 3 * B_sum := by
        linarith only [hlog1_pos, hlog2_pos, hlog3_pos]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (Real.log N_r) ^ 2 by positivity)
      linarith only [this]
    linarith only [ha, hb', hc, hd]
  have htail_sq : Real.log (2 * C_poly) +
      (deg_poly + d + 1 : ℝ) * (3 * Real.log N_r) ≤ 3 * B_sum * (Real.log N_r) ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left h1_le_sq hlog2_pos
    have hb' := mul_le_mul_of_nonneg_left hlogN_sq (show 0 ≤ (deg_poly + d + 1 : ℝ) * 3 by positivity)
    have hc := mul_le_mul_of_nonneg_right hq2_le (show 0 ≤ 3 * (Real.log N_r) ^ 2 by positivity)
    have hd : Real.log (2 * C_poly) * (Real.log N_r) ^ 2 +
        (deg_all : ℝ) * (3 * (Real.log N_r) ^ 2) ≤ 3 * B_sum * (Real.log N_r) ^ 2 := by
      have : Real.log (2 * C_poly) + 3 * (deg_all : ℝ) ≤ 3 * B_sum := by
        linarith only [hlog1_pos, hlog2_pos, hlog3_pos]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ (Real.log N_r) ^ 2 by positivity)
      linarith only [this]
    linarith only [ha, hb', hc, hd]
  have hB_sq : (2 * L_fac * Real.log N_r) *
      (Real.log (2 * max 1 (C_exit / κ_min) + 2) + (2 * q_max + 1 : ℝ) * (3 * Real.log N_r)) ≤
      6 * B_sum * L_fac * (Real.log N_r) ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left hlogN_ge1 hlog3_pos
    have hb' := mul_le_mul_of_nonneg_right hq3_le (show 0 ≤ 3 * Real.log N_r by linarith only [hlogN_ge1])
    have hinner' : Real.log (2 * max 1 (C_exit / κ_min) + 2) + (2 * q_max + 1 : ℝ) * (3 * Real.log N_r) ≤
        3 * B_sum * Real.log N_r := by
      have : Real.log (2 * max 1 (C_exit / κ_min) + 2) + 3 * (deg_all : ℝ) ≤ 3 * B_sum := by
        linarith only [hlog1_pos, hlog2_pos, hlog3_pos]
      have := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log N_r by linarith only [hlogN_ge1])
      linarith only [ha, hb', this]
    have hmul := mul_le_mul_of_nonneg_left hinner' (show 0 ≤ 2 * L_fac * Real.log N_r by positivity)
    linarith only [hmul]
  have hsum_le : 3 * B_sum * (Real.log N_r) ^ 2 + 3 * B_sum * (Real.log N_r) ^ 2 +
      6 * B_sum * L_fac * (Real.log N_r) ^ 2 ≤ 10 * B_sum * L_fac * (Real.log N_r) ^ 2 := by
    have h6 : 6 * B_sum ≤ 4 * B_sum * L_fac := by
      have := mul_le_mul_of_nonneg_left hL_ge4 hB_sum_nn
      linarith only [this, hB_sum_nn]
    have := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (Real.log N_r) ^ 2 by positivity)
    linarith only [this]
  linarith only [hlog_le, hlog_pref, hlog_tail, hterm_B, hpref_sq, htail_sq, hB_sq, hsum_le, h1_le_sq]

/-! ### Main per-level exponential upper bound (Steps F + G) -/

set_option maxHeartbeats 1200000 in
/-- **Steps F + G (Per-level exponential upper bound, uniform in discount `0 ≤ α ≤ 1`).**
Under `ResetRowsHypothesis N κ`, for any weakly reversible network `N` and positive anchor
family `o V / V → xstar > 0`, there exist `M_hi ≥ 1` and `V_hi ≥ 1` such that for all `V ≥ V_hi`,
all `0 ≤ α ≤ 1`, every discounted-balanced probability `p` on the communicating class of `o V`,
and every count `n` with `M_hi * V ≤ (totalMass n : ℝ)`:
`p n ≤ Real.exp (-(totalMass n : ℝ))`. -/
theorem level_bound_of_resetRows (N : Network S) [Nonempty S] (hWR : N.WeaklyReversible)
    (κ : N.RateConstants) (hReset : ResetRowsHypothesis N κ)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q))) :
    ∃ (M_hi V_hi : ℝ), 1 ≤ M_hi ∧ 1 ≤ V_hi ∧
      ∀ (V : ℝ) (hV : 0 < V), V_hi ≤ V →
        ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
          ∀ (p : (S → ℕ) → ℝ),
            HasSum p 1 →
            (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
            IsDiscountedBalanced N (N.volumeScale κ V hV) (o V) α p →
            ∀ n : S → ℕ, M_hi * V ≤ (totalMass n : ℝ) →
              p n ≤ Real.exp (-(totalMass n : ℝ)) := by
  classical
  -- 1. Unpack Step E (`hReset`) and Step G (`exists_uniform_descent_word`)
  rcases hReset with ⟨ρ, θ, R_min, C_exp, C_base, C_poly, deg_poly,
    hρ_pos, hρ_half, hθ_pos, hθ_lt1, hR_min2, hC_exp_nn, hC_base1, hC_poly1, hReset_at⟩
  obtain ⟨R_G, V_G, η, L_desc, M_desc, M_step, hRG1, hVG1, hη_pos, hL_desc1, hM_desc1, hM_step1,
    hst_bd, hdesc⟩ := exists_uniform_descent_word N hWR κ o xstar hxstar ho
  set d : ℕ := Fintype.card S with hd_def
  set q_mol : ℕ := d * M_step with hq_mol_def
  have hq_mol_mass : ∀ n : S → ℕ, ∀ r : N.R, N.Enabled n r →
      totalMass (N.fireCount n r) ≤ totalMass n + q_mol := by
    intro n r hen
    unfold totalMass
    have h1 : ∑ q : S, N.fireCount n r q ≤ ∑ q : S, (n q + M_step) := by
      refine Finset.sum_le_sum fun q _ => ?_
      rw [N.fireCount_of_enabled hen]; dsimp only
      have := (hst_bd r q).2; omega
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
    rw [hq_mol_def]; exact h1
  -- Rate bounds `κ_min`, `q_max`, `C_exit`
  obtain ⟨κ_min, hκ_min_pos, hκ_min_le⟩ : ∃ c : ℝ, 0 < c ∧ ∀ r : N.R, c ≤ κ.k r := by
    by_cases hne : (Finset.univ : Finset N.R).Nonempty
    · exact ⟨Finset.univ.inf' hne κ.k,
        (Finset.lt_inf'_iff hne).mpr fun r _ => κ.positive r,
        fun r => Finset.inf'_le κ.k (Finset.mem_univ r)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun r => absurd (Finset.mem_univ r) (by simp [hne])⟩
  set q_max : ℕ := 1 + Finset.univ.sup fun r : N.R => N.srcMol r with hq_max_def
  have hmol_le : ∀ r : N.R, N.srcMol r ≤ q_max := fun r => by
    have := Finset.le_sup (f := fun r : N.R => N.srcMol r) (Finset.mem_univ r)
    omega
  set C_exit : ℝ := 1 + ∑ r : N.R, κ.k r with hC_exit_def
  have hC_exit_ge1 : 1 ≤ C_exit := by
    have : 0 ≤ ∑ r : N.R, κ.k r := Finset.sum_nonneg fun r _ => (κ.positive r).le
    linarith
  -- Anchor mass bound `C_o`
  set C_o : ℝ := 1 + ∑ q : S, xstar q with hC_o_def
  have hC_o_pos : 0 < C_o := by
    have : 0 ≤ ∑ q : S, xstar q := Finset.sum_nonneg fun q _ => (hxstar q).le
    linarith
  have hev_anchor : ∀ᶠ V : ℝ in atTop, (totalMass (o V) : ℝ) ≤ C_o * V := by
    have hlim : Tendsto (fun V : ℝ => ∑ q : S, (o V q : ℝ) / V) atTop
        (𝓝 (∑ q : S, xstar q)) := tendsto_finsetSum _ fun q _ => ho q
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (Iic_mem_nhds (show ∑ q : S, xstar q < C_o by linarith))] with V hV hle
    have h1 := mul_le_mul_of_nonneg_right hle hV.le
    have h2 : (∑ q : S, (o V q : ℝ) / V) * V = (totalMass (o V) : ℝ) := by
      unfold totalMass; rw [Nat.cast_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => div_mul_cancel₀ _ hV.ne'
    linarith
  obtain ⟨V_anc, hV_anc⟩ := eventually_atTop.mp hev_anchor
  -- 2. Choose huge constant `M_hi ≥ 1` covering ALL asymptotic thresholds simultaneously!
  -- Constants for the `log`-polynomial vs `√N_tot` comparison in Step G
  set deg_all : ℕ := deg_poly + d + 2 * q_max + 4 with hdeg_all_def
  set K_rep : ℝ := (2 * (deg_poly + d + 2 : ℝ) + Real.log (4 * C_poly)) / Real.log 2 + 2
    with hK_rep_def
  have hK_rep_ge2 : 2 ≤ K_rep := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnum : 0 ≤ 2 * (deg_poly + d + 2 : ℝ) + Real.log (4 * C_poly) := by
      have : 0 ≤ Real.log (4 * C_poly) := Real.log_nonneg (by linarith)
      positivity
    linarith [div_nonneg hnum hlog2.le]
  set C_big_log : ℝ :=
    10 * (Real.log (2 * (L_desc : ℝ) * K_rep / (ρ * κ_min) + 4) +
     Real.log (2 * C_poly) +
     Real.log (2 * max 1 (C_exit / κ_min) + 2) +
     (deg_all : ℝ) + 4) * ((L_desc : ℝ) * K_rep + 4) + 20 with hC_big_log_def
  obtain ⟨N_log_thr, hN_log_thr⟩ := eventually_atTop.mp (eventually_log_sq_le_sqrt C_big_log)
  -- Threshold on `R` so `log R` beats all linear-in-`N_tot` constants
  set A_lin : ℝ :=
    C_exp + Real.log C_base + Real.log C_poly + (deg_poly : ℝ) + 4 with hA_lin_def
  have hA_lin_pos : 0 < A_lin := by
    have h1 : 0 ≤ Real.log C_base := Real.log_nonneg hC_base1
    have h2 : 0 ≤ Real.log C_poly := Real.log_nonneg hC_poly1
    linarith
  set R_thr : ℝ := max (max R_min R_G)
    (max (Real.exp (32 * A_lin / θ))
      (max ((4 * ((d : ℝ) + 2) / η) ^ (1 / θ) + 2)
        (max (16 * ((L_desc + 1 : ℕ) : ℝ) * (q_mol : ℝ) + 16)
          (max (8 * C_o + 8)
            (max N_log_thr
              (max (Real.exp (16 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η))
                100)))))) with hR_thr_def
  set M_hi : ℝ := max 1 R_thr with hM_hi_def
  set V_hi : ℝ := max 1 (max V_G V_anc) with hV_hi_def
  refine ⟨M_hi, V_hi, le_max_left _ _, le_max_left _ _, fun V hV hV_ge α hα0 hα1 p hpsum hpsupp hb n hnm => ?_⟩
  have hV1 : 1 ≤ V := le_trans (le_max_left _ _) hV_ge
  have hV_G_le : V_G ≤ V := le_trans (le_trans (le_max_left _ _) (le_max_right 1 _)) hV_ge
  have hV_anc_le : V_anc ≤ V := le_trans (le_trans (le_max_right _ _) (le_max_right 1 _)) hV_ge
  set κV := N.volumeScale κ V hV with hκV_def
  set m : ℕ := totalMass n with hm_def
  set N_tot : ℕ := 2 * m with hN_tot_def
  set R : ℝ := (N_tot : ℝ) / V with hR_def
  have hN_ge_2MV : 2 * M_hi * V ≤ (N_tot : ℝ) := by
    rw [hN_tot_def]; push_cast; linarith
  have hR_ge_M : M_hi ≤ R := by
    rw [hR_def, le_div_iff₀ hV]; linarith [show 0 < M_hi * V by positivity]
  have hR_ge_thr : R_thr ≤ R := le_trans (le_max_right _ _) hR_ge_M
  have hN_ge_R : R ≤ (N_tot : ℝ) := by
    rw [hR_def]; exact div_le_self (Nat.cast_nonneg _) hV1
  have hN_ge_100 : (100 : ℝ) ≤ (N_tot : ℝ) := by
    have : (100 : ℝ) ≤ R_thr :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _))))))
    linarith
  have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by linarith
  have hR_ge_Rmin : R_min ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR_ge_thr
  have hR_ge_RG : R_G ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR_ge_thr
  have hN_ge_RminV : R_min * V ≤ (N_tot : ℝ) := by
    rw [hR_def, le_div_iff₀ hV] at hR_ge_Rmin; exact hR_ge_Rmin
  have hN_ge_RGV : R_G * V ≤ (N_tot : ℝ) := by
    rw [hR_def, le_div_iff₀ hV] at hR_ge_RG; exact hR_ge_RG
  have hR_ge2 : 2 ≤ R := le_trans hR_min2 hR_ge_Rmin
  have hR_pos : 0 < R := by linarith
  have hlogR_ge : 32 * A_lin / θ ≤ Real.log R := by
    have h1 : Real.exp (32 * A_lin / θ) ≤ R :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge_thr
    calc 32 * A_lin / θ = Real.log (Real.exp (32 * A_lin / θ)) := (Real.log_exp _).symm
      _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) h1
  have hθlogR_ge : 32 * A_lin ≤ θ * Real.log R := by
    have := mul_le_mul_of_nonneg_left hlogR_ge hθ_pos.le
    rwa [mul_div_cancel₀ _ hθ_pos.ne'] at this
  -- 3. Instantiate Step E (`ResetRowsData`) at `(V, N_tot)`!
  obtain ⟨RD⟩ := hReset_at V hV1 N_tot hN_ge_RminV
  set t : ℝ := R ^ θ with ht_def
  have ht_pos : 0 < t := Real.rpow_pos_of_pos hR_pos θ
  have hlog_t : Real.log t = θ * Real.log R := by
    rw [ht_def, Real.log_rpow hR_pos]
  set w : ℝ := Real.exp (Real.sqrt (N_tot : ℝ)) with hw_def
  set P_N : ℝ := C_poly * ((N_tot : ℝ) + 1) ^ deg_poly with hPN_def
  have hPN_ge1 : 1 ≤ P_N := by
    have : (1 : ℝ) ≤ ((N_tot : ℝ) + 1) ^ deg_poly := one_le_pow₀ (by linarith)
    nlinarith
  have hPN_pos : 0 < P_N := by linarith
  have hexp1_le4 : Real.exp 1 ≤ 4 := by
    have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
    have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [Real.exp_neg] at h1
      have hpos := Real.exp_pos (1 / 2 : ℝ)
      have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
      rw [inv_mul_cancel₀ hpos.ne'] at hmul
      linarith only [hmul]
    have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_add]; norm_num
    have h4 := mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
    linarith only [h3, h4]
  have hlog_PN_le : Real.log P_N ≤ (Real.log C_poly + (deg_poly : ℝ)) * Real.log ((N_tot : ℝ) + 1) := by
    rw [hPN_def, Real.log_mul (by linarith) (by positivity), Real.log_pow]
    have hlog1 : 1 ≤ Real.log ((N_tot : ℝ) + 1) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((N_tot : ℝ) + 1) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlogC : 0 ≤ Real.log C_poly := Real.log_nonneg hC_poly1
    nlinarith
  have hlogN1_le_N : Real.log ((N_tot : ℝ) + 1) ≤ (N_tot : ℝ) / 8 := by
    have hexp : (N_tot : ℝ) + 1 ≤ Real.exp ((N_tot : ℝ) / 8) := by
      have hsq := Real.sum_le_exp_of_nonneg (show 0 ≤ (N_tot : ℝ) / 8 by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
        Nat.cast_ofNat] at hsq
      have h128 : (128 : ℝ) ≤ (N_tot : ℝ) := by
        have h100_thr : (100 : ℝ) ≤ R_thr :=
          le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_max_right _ _))))))
        have h100_M : (100 : ℝ) ≤ M_hi := le_trans h100_thr (le_max_right _ _)
        have h200 : (200 : ℝ) ≤ 2 * M_hi * V := by
          have := mul_le_mul h100_M hV1 (by norm_num) (by linarith only [h100_M])
          linarith only [this]
        linarith only [h200, hN_ge_2MV]
      have hmul := mul_le_mul_of_nonneg_right h128 hN_pos.le
      linarith only [hsq, hmul, hN_pos]
    calc Real.log ((N_tot : ℝ) + 1) ≤ Real.log (Real.exp ((N_tot : ℝ) / 8)) :=
          Real.log_le_log (by linarith) hexp
      _ = (N_tot : ℝ) / 8 := Real.log_exp _
  have hsqrtN_le : Real.sqrt (N_tot : ℝ) ≤ (N_tot : ℝ) / 8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  -- 4. Cap `H = t ^ (7 * N_tot / 8)` and collar / inner inequalities
  set H : ℝ := t ^ (7 * (N_tot : ℝ) / 8) with hH_def
  have hH_pos : 0 < H := Real.rpow_pos_of_pos ht_pos _
  have hlog_H : Real.log H = (7 * (N_tot : ℝ) / 8) * (θ * Real.log R) := by
    rw [hH_def, Real.log_rpow ht_pos, hlog_t]
  -- Collar: `N_tot - q_mol ≤ totalMass z ≤ N_tot → H ≤ RD.D z`
  have hcollar : ∀ z : S → ℕ, N_tot - q_mol ≤ totalMass z → totalMass z ≤ N_tot → H ≤ RD.D z := by
    intro z hzlo hzhi
    have hDlo := RD.hD_lo z hzhi
    have hElo := RD.hE_lo z hzhi
    refine le_trans ?_ (le_trans (div_le_div_of_nonneg_right hElo (by positivity)) hDlo)
    rw [le_div_iff₀ (mul_pos (Real.exp_pos _) hPN_pos)]
    -- Compare logs!
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul hH_pos.ne' (by positivity), Real.log_mul (Real.exp_pos _).ne' hPN_pos.ne',
      Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      hlog_H, hlog_t]
    have hq_le : (q_mol : ℝ) ≤ (N_tot : ℝ) / 16 := by
      have h1 : 16 * ((L_desc + 1 : ℕ) : ℝ) * (q_mol : ℝ) + 16 ≤ R_thr :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
          (le_max_right _ _)))
      have hL1 : (1 : ℝ) ≤ ((L_desc + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ L_desc + 1)
      have h2 : 16 * (q_mol : ℝ) ≤ 16 * ((L_desc + 1 : ℕ) : ℝ) * (q_mol : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) q_mol]
      linarith
    have hz_ge : (N_tot : ℝ) - (N_tot : ℝ) / 16 ≤ (totalMass z : ℝ) := by
      have h1 : (N_tot : ℝ) - (q_mol : ℝ) ≤ (totalMass z : ℝ) := by
        have : N_tot ≤ totalMass z + q_mol := by omega
        have : (N_tot : ℝ) ≤ (totalMass z : ℝ) + (q_mol : ℝ) := by exact_mod_cast this
        linarith
      linarith
    have h1 : (Real.log C_poly + (deg_poly : ℝ)) * Real.log ((N_tot : ℝ) + 1) ≤
        (Real.log C_poly + (deg_poly : ℝ)) * ((N_tot : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hlogN1_le_N (by
        have := Real.log_nonneg hC_poly1; positivity)
    have h2 : 2 * A_lin * (N_tot : ℝ) ≤ ((N_tot : ℝ) / 16) * (θ * Real.log R) := by
      have hmul := mul_le_mul_of_nonneg_left hθlogR_ge (show 0 ≤ (N_tot : ℝ) / 16 by positivity)
      linarith only [hmul]
    have h3 : (7 * (N_tot : ℝ) / 8) * (θ * Real.log R) + ((N_tot : ℝ) / 16) * (θ * Real.log R) ≤
        (totalMass z : ℝ) * (θ * Real.log R) := by
      have hθR_nn : 0 ≤ θ * Real.log R := by linarith only [hθlogR_ge, hA_lin_pos]
      have hmul := mul_le_mul_of_nonneg_right hz_ge hθR_nn
      linarith only [hmul]
    have h4 : Real.sqrt (N_tot : ℝ) + Real.log P_N + C_exp * (N_tot : ℝ) ≤ 2 * A_lin * (N_tot : ℝ) := by
      have hC_base_nn : 0 ≤ Real.log C_base * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_base1) hN_pos.le
      have hC_poly_nn : 0 ≤ Real.log C_poly * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_poly1) hN_pos.le
      have hdeg_nn : 0 ≤ (deg_poly : ℝ) * (N_tot : ℝ) := by positivity
      have hC_exp_nn' : 0 ≤ C_exp * (N_tot : ℝ) := mul_nonneg hC_exp_nn hN_pos.le
      have hA_mul : A_lin * (N_tot : ℝ) =
          C_exp * (N_tot : ℝ) + Real.log C_base * (N_tot : ℝ) +
          Real.log C_poly * (N_tot : ℝ) + (deg_poly : ℝ) * (N_tot : ℝ) + 4 * (N_tot : ℝ) := by
        rw [hA_lin_def]; ring
      linarith only [hsqrtN_le, hlog_PN_le, h1, hC_base_nn, hC_poly_nn, hdeg_nn, hC_exp_nn', hA_mul, hN_pos]
    linarith only [h2, h3, h4]
  -- Inner: `totalMass z ≤ m → RD.D z < H`
  have hinner : ∀ z : S → ℕ, totalMass z ≤ m → RD.D z < H := by
    intro z hzm
    have hzhi : totalMass z ≤ N_tot := by omega
    have hDhi := RD.hD_hi z hzhi
    have hEhi := RD.hE_hi z hzhi
    refine lt_of_le_of_lt (hDhi.trans (mul_le_mul_of_nonneg_left hEhi hPN_pos.le)) ?_
    rw [← Real.log_lt_log_iff (by positivity) hH_pos]
    rw [Real.log_mul hPN_pos.ne' (by positivity), Real.log_pow,
      Real.log_mul (by linarith) ht_pos.ne', hlog_H, hlog_t]
    have hzmR : (totalMass z : ℝ) ≤ (N_tot : ℝ) / 2 := by
      have : (2 : ℝ) * (totalMass z : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (by omega : 2 * totalMass z ≤ N_tot)
      linarith only [this]
    have h1 : (Real.log C_poly + (deg_poly : ℝ)) * Real.log ((N_tot : ℝ) + 1) ≤
        (Real.log C_poly + (deg_poly : ℝ)) * ((N_tot : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hlogN1_le_N (by have := Real.log_nonneg hC_poly1; positivity)
    have h2 : (totalMass z : ℝ) * (Real.log C_base + θ * Real.log R) ≤
        ((N_tot : ℝ) / 2) * (Real.log C_base + θ * Real.log R) :=
      mul_le_mul_of_nonneg_right hzmR (by have := Real.log_nonneg hC_base1; linarith only [this, hθlogR_ge, hA_lin_pos])
    have h3 : 12 * A_lin * (N_tot : ℝ) ≤ (3 * (N_tot : ℝ) / 8) * (θ * Real.log R) := by
      have hmul := mul_le_mul_of_nonneg_left hθlogR_ge (show 0 ≤ 3 * (N_tot : ℝ) / 8 by positivity)
      linarith only [hmul]
    have h4 : Real.log P_N + ((N_tot : ℝ) / 2) * Real.log C_base < 12 * A_lin * (N_tot : ℝ) := by
      have hC_base_nn : 0 ≤ Real.log C_base * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_base1) hN_pos.le
      have hC_poly_nn : 0 ≤ Real.log C_poly * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_poly1) hN_pos.le
      have hdeg_nn : 0 ≤ (deg_poly : ℝ) * (N_tot : ℝ) := by positivity
      have hC_exp_nn' : 0 ≤ C_exp * (N_tot : ℝ) := mul_nonneg hC_exp_nn hN_pos.le
      have hA_mul : A_lin * (N_tot : ℝ) =
          C_exp * (N_tot : ℝ) + Real.log C_base * (N_tot : ℝ) +
          Real.log C_poly * (N_tot : ℝ) + (deg_poly : ℝ) * (N_tot : ℝ) + 4 * (N_tot : ℝ) := by
        rw [hA_lin_def]; ring
      linarith only [hlog_PN_le, h1, hC_base_nn, hC_poly_nn, hdeg_nn, hC_exp_nn', hA_mul, hN_pos]
    linarith only [h2, h3, h4]
  -- 5. Define capped observable `F`, unsaturated set `U`, and variation `G`
  let F : (S → ℕ) → ℝ := fun z => if totalMass z ≤ N_tot then min (RD.D z) H else H
  let Ball : Finset (S → ℕ) :=
    (Fintype.piFinset fun _ : S => Finset.range (N_tot + 1)).filter fun z => totalMass z ≤ N_tot
  have hmem_Ball : ∀ z : S → ℕ, z ∈ Ball ↔ totalMass z ≤ N_tot := by
    intro z
    simp only [Ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hz q
    have hq : z q ≤ totalMass z :=
      Finset.single_le_sum (f := fun s => z s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  let U : Finset (S → ℕ) := Ball.filter fun z => RD.D z < H
  have hmem_U : ∀ z : S → ℕ, z ∈ U ↔ totalMass z ≤ N_tot ∧ RD.D z < H := fun z => by
    simp [U, hmem_Ball]
  let G : (S → ℕ) → ℝ := fun z =>
    ∑ r : N.R, N.stochasticMassActionRate κV z r * |F (N.fireCount z r) - F z|
  -- Pointwise Step F inequality: `L F z + ρ * G z ≤ if z ∈ U then lam_sw * (D z - E z) else 0`
  have hstepF : ∀ z : S → ℕ,
      N.observableGenerator κV F z + ρ * G z ≤
        if z ∈ U then RD.lam_sw * (RD.D z - RD.E z) else 0 := by
    intro z
    by_cases hzU : z ∈ U
    · rw [ite_eq_left hzU]
      obtain ⟨hz_mass, hz_ltH⟩ := (hmem_U z).mp hzU
      have hz_interior : totalMass z + q_mol ≤ N_tot := by
        by_contra hgt
        push Not at hgt
        have hcol := hcollar z (by omega) hz_mass
        linarith
      have hF_z : F z = min (RD.D z) H := by simp [F, hz_mass]
      have hF_fire : ∀ r : N.R, N.Enabled z r →
          F (N.fireCount z r) = min (RD.D (N.fireCount z r)) H := fun r hen => by
        have hfm : totalMass (N.fireCount z r) ≤ N_tot :=
          le_trans (hq_mol_mass z r hen) hz_interior
        simp [F, hfm]
      have hrc := robust_cap (fun r => N.stochasticMassActionRate κV z r)
        (fun r => RD.D (N.fireCount z r)) (RD.D z) H (RD.lam_sw * (RD.D z - RD.E z)) ρ
        (fun r => N.stochasticMassActionRate_nonneg κV z r) hρ_pos.le (by linarith) hz_ltH
        (fun a ha => by have := RD.hrow z hz_mass a ha; linarith)
      have hL_eq : N.observableGenerator κV F z =
          ∑ r : N.R, N.stochasticMassActionRate κV z r *
            (min (RD.D (N.fireCount z r)) H - min (RD.D z) H) := by
        unfold observableGenerator
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hen : N.Enabled z r
        · rw [hF_z, hF_fire r hen]
        · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul, zero_mul]
      have hG_eq : G z =
          ∑ r : N.R, N.stochasticMassActionRate κV z r *
            |min (RD.D (N.fireCount z r)) H - min (RD.D z) H| := by
        dsimp [G]
        refine Finset.sum_congr rfl fun r _ => ?_
        by_cases hen : N.Enabled z r
        · rw [hF_z, hF_fire r hen]
        · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul, zero_mul]
      rw [hL_eq, hG_eq]
      exact hrc
    · rw [ite_eq_right hzU]
      have hF_z : F z = H := by
        dsimp [F]
        split_ifs with hm
        · have hge : H ≤ RD.D z := by
            by_contra hlt; push Not at hlt; exact hzU ((hmem_U z).mpr ⟨hm, hlt⟩)
          exact min_eq_right hge
        · rfl
      have hF_le : ∀ w', F w' ≤ H := fun w' => by
        dsimp [F]; split_ifs
        · exact min_le_right _ _
        · exact le_rfl
      have hsc := saturated_cap (fun r => N.stochasticMassActionRate κV z r)
        (fun r => F (N.fireCount z r)) H H ρ
        (fun r => N.stochasticMassActionRate_nonneg κV z r) (by linarith) le_rfl
      have hL_eq : N.observableGenerator κV F z =
          ∑ r : N.R, N.stochasticMassActionRate κV z r *
            (min (F (N.fireCount z r)) H - min H H) := by
        unfold observableGenerator
        refine Finset.sum_congr rfl fun r _ => by
          rw [hF_z, min_eq_left (hF_le _), min_self]
      have hG_eq : G z =
          ∑ r : N.R, N.stochasticMassActionRate κV z r *
            |min (F (N.fireCount z r)) H - min H H| := by
        dsimp [G]
        refine Finset.sum_congr rfl fun r _ => by
          rw [hF_z, min_eq_left (hF_le _), min_self]
      rw [hL_eq, hG_eq]
      exact hsc
  -- 6. Average against `p` using `tsum_mul_observableGenerator_discounted_const`!
  have hfin_F : {z : S → ℕ | F z ≠ H}.Finite :=
    U.finite_toSet.subset fun z hz => by
      by_contra hnot
      apply hz
      dsimp [F]
      split_ifs with hm
      · have hge : H ≤ RD.D z := by
          by_contra hlt; push Not at hlt; exact hnot ((hmem_U z).mpr ⟨hm, hlt⟩)
        exact min_eq_right hge
      · rfl
  have havg_L := tsum_mul_observableGenerator_discounted_const N κV hb F H hfin_F
  -- Since `HasSum p 1` and `F ≥ 0`, `∑' z, p z * (F z - H) - (F (o V) - H) ≥ -F (o V) ≥ -RD.D (o V)`!
  have ho_mass_le : totalMass (o V) ≤ N_tot / 8 := by
    have h1 : (totalMass (o V) : ℝ) ≤ C_o * V := hV_anc V hV_anc_le
    have h2 : 8 * C_o + 8 ≤ R_thr :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))
    have h3 : 8 * (totalMass (o V) : ℝ) + 8 ≤ (N_tot : ℝ) := by
      have hmul : 8 * C_o * V + 8 * V ≤ (N_tot : ℝ) := by
        have := mul_le_mul_of_nonneg_right (le_trans h2 hR_ge_thr) hV.le
        rw [hR_def, div_mul_cancel₀ _ hV.ne'] at this; linarith only [this]
      linarith only [h1, hV1, hmul]
    have h4 : 8 * totalMass (o V) + 8 ≤ N_tot := by exact_mod_cast h3
    omega
  have hF_nn : ∀ z, 0 ≤ F z := fun z => by
    dsimp [F]; split_ifs
    · exact le_min (RD.hD_pos z).le hH_pos.le
    · exact hH_pos.le
  have havg_L_ge : -(α * RD.D (o V)) ≤ ∑' z, p z * N.observableGenerator κV F z := by
    rw [havg_L]
    have hF_o_le : F (o V) ≤ RD.D (o V) := by
      have ho_le : totalMass (o V) ≤ N_tot := by omega
      simp only [F, ho_le, ↓reduceIte]; exact min_le_left _ _
    have hF_bdd : ∀ z, p z * F z ≤ p z * H := fun z =>
      mul_le_mul_of_nonneg_left (by dsimp [F]; split_ifs; exact min_le_right _ _; exact le_rfl) (hb.1 z)
    have hs_pF : Summable fun z => p z * F z :=
      Summable.of_nonneg_of_le (fun z => mul_nonneg (hb.1 z) (hF_nn z)) hF_bdd
        (hpsum.summable.mul_right H)
    have hsplit : ∑' z, p z * (F z - H) = (∑' z, p z * F z) - H := by
      have heq : (fun z => p z * (F z - H)) = fun z => p z * F z - p z * H := by
        funext z; ring
      rw [heq, hs_pF.tsum_sub (hpsum.summable.mul_right H), tsum_mul_right, hpsum.tsum_eq, one_mul]
    rw [hsplit]
    have htsum_nn : 0 ≤ ∑' z, p z * F z := tsum_nonneg fun z => mul_nonneg (hb.1 z) (hF_nn z)
    have h1 : -RD.D (o V) ≤ (∑' z, p z * F z) - H - (F (o V) - H) := by linarith
    have := mul_le_mul_of_nonneg_left h1 hα0
    linarith
  -- Finite support of `observableGenerator κV F` and `G`!
  let S_supp : Finset (S → ℕ) :=
    U ∪ Finset.univ.biUnion fun r : N.R => U.image fun z => N.predCount z r
  have hsupp_LG : ∀ z ∉ S_supp, N.observableGenerator κV F z = 0 ∧ G z = 0 := by
    intro z hz
    have hFz : F z = H := by
      by_contra hne
      exact hz (Finset.mem_union_left _ (by
        have : z ∈ {w | F w ≠ H} := hne
        -- `F z ≠ H → z ∈ U`
        dsimp [F] at hne
        split_ifs at hne with hm
        · have hlt : RD.D z < H := by
            by_contra hge; push Not at hge; exact hne (min_eq_right hge)
          exact (hmem_U z).mpr ⟨hm, hlt⟩
        · exact absurd rfl hne))
    have hFfire : ∀ r : N.R, N.Enabled z r → F (N.fireCount z r) = H := by
      intro r hen
      by_contra hne
      apply hz
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
      refine Finset.mem_image.mpr ⟨N.fireCount z r, ?_, N.predCount_fireCount hen⟩
      dsimp [F] at hne
      split_ifs at hne with hm
      · have hlt : RD.D (N.fireCount z r) < H := by
          by_contra hge; push Not at hge; exact hne (min_eq_right hge)
        exact (hmem_U _).mpr ⟨hm, hlt⟩
      · exact absurd rfl hne
    constructor
    · unfold observableGenerator
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hen : N.Enabled z r
      · rw [hFz, hFfire r hen, sub_self, mul_zero]
      · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul]
    · dsimp [G]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hen : N.Enabled z r
      · rw [hFz, hFfire r hen, sub_self, abs_zero, mul_zero]
      · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul]
  have hs_L : Summable fun z => p z * N.observableGenerator κV F z :=
    summable_of_ne_finset_zero (s := S_supp) fun z hz => by rw [(hsupp_LG z hz).1, mul_zero]
  have hs_G : Summable fun z => p z * G z :=
    summable_of_ne_finset_zero (s := S_supp) fun z hz => by rw [(hsupp_LG z hz).2, mul_zero]
  have hs_rhs : Summable fun z => p z * (if z ∈ U then RD.lam_sw * (RD.D z - RD.E z) else 0) :=
    summable_of_ne_finset_zero (s := U) fun z hz => by simp [hz]
  have hmain_avg :
      ρ * (∑' z, p z * G z) + RD.lam_sw * (∑ z ∈ U, p z * RD.E z) ≤
        RD.lam_sw * (∑ z ∈ U, p z * RD.D z) + α * RD.D (o V) := by
    have h1 := (hs_L.add (hs_G.mul_left ρ)).tsum_le_tsum
      (fun z => by
        have := mul_le_mul_of_nonneg_left (hstepF z) (hb.1 z)
        linarith) hs_rhs
    rw [hs_L.tsum_add (hs_G.mul_left ρ), tsum_mul_left] at h1
    have hrhs_eq : ∑' z, p z * (if z ∈ U then RD.lam_sw * (RD.D z - RD.E z) else 0) =
        RD.lam_sw * (∑ z ∈ U, p z * RD.D z) - RD.lam_sw * (∑ z ∈ U, p z * RD.E z) := by
      rw [tsum_eq_sum (s := U) (fun z hz => by simp [hz])]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z hz => by simp [hz]; ring
    rw [hrhs_eq] at h1
    linarith [havg_L_ge]
  -- 7. Pick `x ∈ U` maximizing `p z * RD.D z` over `U`!
  have hn_in_U : n ∈ U := (hmem_U n).mpr ⟨by omega, hinner n le_rfl⟩
  obtain ⟨x, hx_mem, hx_max⟩ := U.exists_max_image (fun z => p z * RD.D z) ⟨n, hn_in_U⟩
  set Z : ℝ := p x * RD.D x with hZ_def
  -- Helper: dividing a bound `Z ≤ w * P_N^2 * (C_base * t) ^ (N_tot / 8)` by `RD.D n` gives `p n ≤ exp (-m)`!
  have hfinish : Z ≤ w * P_N ^ 2 * (C_base * t) ^ (N_tot / 8) → p n ≤ Real.exp (-(m : ℝ)) := by
    intro hZ_le
    have hpn_Z : p n * RD.D n ≤ Z := hx_max n hn_in_U
    have hDn_lo : t ^ m * Real.exp (-C_exp * (N_tot : ℝ)) / (w * P_N) ≤ RD.D n := by
      have h1 := RD.hD_lo n (by omega)
      have h2 := RD.hE_lo n (by omega)
      exact le_trans (div_le_div_of_nonneg_right h2 (by positivity)) h1
    have hpn_le : p n ≤ Z / (t ^ m * Real.exp (-C_exp * (N_tot : ℝ)) / (w * P_N)) := by
      have hlo_pos : 0 < t ^ m * Real.exp (-C_exp * (N_tot : ℝ)) / (w * P_N) := by positivity
      rw [le_div_iff₀ hlo_pos]
      exact le_trans (mul_le_mul_of_nonneg_left hDn_lo (hb.1 n)) hpn_Z
    refine hpn_le.trans ?_
    have hlo_pos : 0 < t ^ m * Real.exp (-C_exp * (N_tot : ℝ)) / (w * P_N) := by positivity
    rw [div_le_iff₀ hlo_pos]
    refine hZ_le.trans ?_
    rw [← Real.log_le_log_iff (by positivity) (by positivity)]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (Real.exp_pos _).ne' (by positivity),
      Real.log_pow, Real.log_pow, Real.log_mul (by linarith) ht_pos.ne',
      Real.log_mul (Real.exp_pos _).ne' hlo_pos.ne', Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (Real.exp_pos _).ne' hPN_pos.ne',
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp, hlog_t]
    have hN8_le : ((N_tot / 8 : ℕ) : ℝ) ≤ (N_tot : ℝ) / 8 := by
      have : 8 * (N_tot / 8) ≤ N_tot := Nat.mul_div_le N_tot 8
      have : (8 : ℝ) * ((N_tot / 8 : ℕ) : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast this
      linarith
    have hm_eq : (m : ℝ) = (N_tot : ℝ) / 2 := by rw [hN_tot_def]; push_cast; ring
    have h1 : (Real.log C_poly + (deg_poly : ℝ)) * Real.log ((N_tot : ℝ) + 1) ≤
        (Real.log C_poly + (deg_poly : ℝ)) * ((N_tot : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hlogN1_le_N (by have := Real.log_nonneg hC_poly1; positivity)
    have h2 : ((N_tot / 8 : ℕ) : ℝ) * (Real.log C_base + θ * Real.log R) ≤
        ((N_tot : ℝ) / 8) * (Real.log C_base + θ * Real.log R) :=
      mul_le_mul_of_nonneg_right hN8_le (by have := Real.log_nonneg hC_base1; linarith)
    have h3 : 12 * A_lin * (N_tot : ℝ) ≤ (3 * (N_tot : ℝ) / 8) * (θ * Real.log R) := by
      have hmul := mul_le_mul_of_nonneg_left hθlogR_ge (show 0 ≤ 3 * (N_tot : ℝ) / 8 by positivity)
      linarith only [hmul]
    have h4 : 2 * Real.sqrt (N_tot : ℝ) + 3 * Real.log P_N + ((N_tot : ℝ) / 8) * Real.log C_base +
        C_exp * (N_tot : ℝ) + (N_tot : ℝ) / 2 ≤ 12 * A_lin * (N_tot : ℝ) := by
      have hC_base_nn : 0 ≤ Real.log C_base * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_base1) hN_pos.le
      have hC_poly_nn : 0 ≤ Real.log C_poly * (N_tot : ℝ) :=
        mul_nonneg (Real.log_nonneg hC_poly1) hN_pos.le
      have hdeg_nn : 0 ≤ (deg_poly : ℝ) * (N_tot : ℝ) := by positivity
      have hC_exp_nn' : 0 ≤ C_exp * (N_tot : ℝ) := mul_nonneg hC_exp_nn hN_pos.le
      have hA_mul : A_lin * (N_tot : ℝ) =
          C_exp * (N_tot : ℝ) + Real.log C_base * (N_tot : ℝ) +
          Real.log C_poly * (N_tot : ℝ) + (deg_poly : ℝ) * (N_tot : ℝ) + 4 * (N_tot : ℝ) := by
        rw [hA_lin_def]; ring
      linarith only [hsqrtN_le, hlog_PN_le, h1, hC_base_nn, hC_poly_nn, hdeg_nn, hC_exp_nn', hA_mul, hN_pos]
    rw [hm_eq]
    linarith only [h2, h3, h4]
  -- Case A: `Z ≤ RD.D (o V) / RD.lam_sw`
  by_cases hZ_small : Z ≤ RD.D (o V) / RD.lam_sw
  · refine hfinish (hZ_small.trans ?_)
    have hDo_le : RD.D (o V) ≤ P_N * (C_base * t) ^ (N_tot / 8) := by
      have ho_le : totalMass (o V) ≤ N_tot := by omega
      have h1 := (RD.hD_hi (o V) ho_le).trans (mul_le_mul_of_nonneg_left (RD.hE_hi (o V) ho_le) hPN_pos.le)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hPN_pos.le)
      have hCt1 : 1 ≤ C_base * t :=
        one_le_mul_of_one_le_of_one_le hC_base1 (Real.one_le_rpow (by linarith) hθ_pos.le)
      exact pow_le_pow_right₀ hCt1 ho_mass_le
    have hinv_lam : 1 / RD.lam_sw ≤ w * P_N := by
      rw [div_le_iff₀ RD.hlam_pos]
      have hw_pos : 0 < w := Real.exp_pos (Real.sqrt (N_tot : ℝ))
      have h1 := RD.hlam_lo
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hw_pos.le hPN_pos.le)
      rw [mul_div_cancel₀ _ (mul_pos hw_pos hPN_pos).ne'] at h2
      linarith only [h2, hV1]
    calc RD.D (o V) / RD.lam_sw
        = RD.D (o V) * (1 / RD.lam_sw) := by ring
      _ ≤ (P_N * (C_base * t) ^ (N_tot / 8)) * (w * P_N) :=
          mul_le_mul hDo_le hinv_lam (div_nonneg zero_le_one RD.hlam_pos.le) (by positivity)
      _ = w * P_N ^ 2 * (C_base * t) ^ (N_tot / 8) := by ring
  -- Case B: `RD.D (o V) / RD.lam_sw < Z`, hence `0 < Z`, `0 < p x`, and `totalMass x < N_tot / 8`!
  · push Not at hZ_small
    have hZ_pos : 0 < Z := lt_trans (div_pos (RD.hD_pos (o V)) RD.hlam_pos) hZ_small
    have hpx_pos : 0 < p x := by
      by_contra hle; push Not at hle
      have : Z ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle (RD.hD_pos x).le
      linarith
    have hpx_le1 : p x ≤ 1 := by
      have := hpsum.summable.le_tsum x fun z _ => hb.1 z
      rwa [hpsum.tsum_eq] at this
    have hx_reach : (N.jumpSystem κV).ReachPos (o V) x := by
      by_contra hnr; have := hpsupp x hnr; linarith
    have hα_Do : α * RD.D (o V) ≤ RD.lam_sw * Z := by
      have h1 : RD.D (o V) ≤ Z * RD.lam_sw := (div_le_iff₀ RD.hlam_pos).mp hZ_small.le
      have h2 : α * RD.D (o V) ≤ 1 * RD.D (o V) :=
        mul_le_mul_of_nonneg_right hα1 (RD.hD_pos (o V)).le
      linarith only [h1, h2]
    have hsum_U : ∑ z ∈ U, p z * RD.D z ≤ (U.card : ℝ) * Z := by
      calc ∑ z ∈ U, p z * RD.D z
          ≤ ∑ _z ∈ U, Z := Finset.sum_le_sum fun z hz => hx_max z hz
        _ = (U.card : ℝ) * Z := by rw [Finset.sum_const, nsmul_eq_mul]
    have hvar_upper : ρ * (∑' z, p z * G z) ≤ RD.lam_sw * ((U.card : ℝ) + 1) * Z := by
      have hE_nn : 0 ≤ RD.lam_sw * (∑ z ∈ U, p z * RD.E z) :=
        mul_nonneg RD.hlam_pos.le (Finset.sum_nonneg fun z _ => mul_nonneg (hb.1 z) (RD.hE_pos z).le)
      have h1 := mul_le_mul_of_nonneg_left hsum_U RD.hlam_pos.le
      linarith
    have hEx_upper : RD.E x ≤ ((U.card : ℝ) + 1) * RD.D x := by
      have hG_nn : 0 ≤ ρ * (∑' z, p z * G z) :=
        mul_nonneg hρ_pos.le (tsum_nonneg fun z => mul_nonneg (hb.1 z)
          (Finset.sum_nonneg fun r _ => mul_nonneg (N.stochasticMassActionRate_nonneg κV z r) (abs_nonneg _)))
      have hsingle : p x * RD.E x ≤ ∑ z ∈ U, p z * RD.E z :=
        Finset.single_le_sum (f := fun z => p z * RD.E z)
          (fun z _ => mul_nonneg (hb.1 z) (RD.hE_pos z).le) hx_mem
      have h1 : RD.lam_sw * (p x * RD.E x) ≤ RD.lam_sw * (((U.card : ℝ) + 1) * (p x * RD.D x)) := by
        have := mul_le_mul_of_nonneg_left hsingle RD.hlam_pos.le
        have h2 := mul_le_mul_of_nonneg_left hsum_U RD.hlam_pos.le
        linarith
      have h2 := le_of_mul_le_mul_left h1 RD.hlam_pos
      have h3 : p x * RD.E x ≤ p x * (((U.card : ℝ) + 1) * RD.D x) := by linarith
      exact le_of_mul_le_mul_left h3 hpx_pos
    -- Prove `totalMass x ≤ N_tot / 8` by contradiction using Step G (`hdesc`)!
    have hx_small : totalMass x ≤ N_tot / 8 := by
      by_contra hbig
      push Not at hbig
      have hx_mass_ge : (N_tot : ℝ) / 8 ≤ ∑ q : S, (x q : ℝ) := by
        have h1 : N_tot < 8 * totalMass x := by omega
        have h2 : (N_tot : ℝ) ≤ 8 * (totalMass x : ℝ) := by exact_mod_cast h1.le
        unfold totalMass at h2; rw [Nat.cast_sum] at h2; linarith
      have hx_reach_κ : (N.jumpSystem κ).ReachPos (o V) x :=
        (reachPos_iff_of_rates N κV κ (o V) x).mp hx_reach
      obtain ⟨w_word, u, hw_len, ⟨q_u, hqu_ge1⟩, hu_le, hu_heavy, hrep_work⟩ :=
        hdesc V (N_tot : ℝ) x hV_G_le hN_ge_RGV hx_reach_κ hx_mass_ge
      -- Choose `k_rep = ⌈K_rep * log N_tot⌉₊`
      set k_rep : ℕ := ⌈K_rep * Real.log (N_tot : ℝ)⌉₊ with hk_rep_def
      have hlogN_ge1 : 1 ≤ Real.log (N_tot : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (N_tot : ℝ) := Real.log_le_log (Real.exp_pos 1) (by linarith [hexp1_le4, hN_ge_100])
      have hk_rep_ge : K_rep * Real.log (N_tot : ℝ) ≤ (k_rep : ℝ) := Nat.le_ceil _
      have hk_rep_lt : (k_rep : ℝ) < K_rep * Real.log (N_tot : ℝ) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hk_rep_pos : 1 ≤ k_rep := Nat.one_le_iff_ne_zero.mpr fun h0 => by
        have hle0 : K_rep * Real.log (N_tot : ℝ) ≤ 0 := Nat.ceil_eq_zero.mp h0
        have hpos : 0 < K_rep * Real.log (N_tot : ℝ) := mul_pos (by linarith only [hK_rep_ge2]) (by linarith only [hlogN_ge1])
        linarith only [hle0, hpos]
      -- Verify `k_rep * M_desc + L_desc * M_step ≤ (η / 2) * N_tot` so `k_rep` repetitions are legal!
      have hk_budget : (k_rep : ℝ) * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ) ≤ (η / 2) * (N_tot : ℝ) := by
        have h1 : Real.log (N_tot : ℝ) ≤ (N_tot : ℝ) / 8 :=
          le_trans (Real.log_le_log hN_pos (by linarith)) hlogN1_le_N
        -- Better: from `R_thr ≥ exp (16 * (K_rep * M_desc + L_desc * M_step) / η)` and `log N / N ≤ log R_thr / R_thr`?
        -- Even simpler: `log (N_tot) ≤ √N_tot` and `N_tot ≥ exp (16 * ... / η)`!
        have hN_ge_exp : Real.exp (16 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η) ≤ (N_tot : ℝ) := by
          have hthr : Real.exp (16 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η) ≤ R_thr :=
            le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
              (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                (le_max_right _ _))))))
          linarith
        have hsqrt_ge8 : 8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η ≤ Real.sqrt (N_tot : ℝ) := by
          have hexp_sq : Real.exp (8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η) ≤ Real.sqrt (N_tot : ℝ) := by
            rw [Real.le_sqrt (Real.exp_pos _).le hN_pos.le, ← Real.exp_nat_mul]
            simpa [show (2 : ℝ) * (8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η) =
              16 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η by ring] using hN_ge_exp
          linarith [Real.add_one_le_exp (8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η)]
        have hlog_le_2sqrt : Real.log (N_tot : ℝ) ≤ 2 * Real.sqrt (N_tot : ℝ) := by
          have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hN_pos)
          rw [Real.log_sqrt hN_pos.le] at this; linarith
        have hprod := mul_le_mul_of_nonneg_right hsqrt_ge8 (Real.sqrt_nonneg (N_tot : ℝ))
        rw [Real.mul_self_sqrt hN_pos.le] at hprod
        have hmul_η := mul_le_mul_of_nonneg_left hprod hη_pos.le
        have heq_η : η * (8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) / η * Real.sqrt (N_tot : ℝ)) =
            8 * (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) * Real.sqrt (N_tot : ℝ) := by
          field_simp [hη_pos.ne']
        rw [heq_η] at hmul_η
        have h2 : (k_rep : ℝ) * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ) ≤
            (K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ)) * (Real.log (N_tot : ℝ) + 1) := by
          have h1 : (k_rep : ℝ) * (M_desc : ℝ) ≤ (K_rep * Real.log (N_tot : ℝ) + 1) * (M_desc : ℝ) :=
            mul_le_mul_of_nonneg_right hk_rep_lt.le (Nat.cast_nonneg _)
          have h2a : (M_desc : ℝ) ≤ K_rep * (M_desc : ℝ) := by
            have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ K_rep by linarith only [hK_rep_ge2]) (Nat.cast_nonneg (α := ℝ) M_desc)
            linarith only [this]
          have h2b : (0 : ℝ) ≤ (L_desc : ℝ) * (M_step : ℝ) * Real.log (N_tot : ℝ) := by positivity
          linarith only [h1, h2a, h2b]
        have h3 : Real.log (N_tot : ℝ) + 1 ≤ 4 * Real.sqrt (N_tot : ℝ) := by
          have h10 : 10 ≤ Real.sqrt (N_tot : ℝ) := by
            rw [Real.le_sqrt (by norm_num) hN_pos.le]; linarith
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3
          (show 0 ≤ K_rep * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ) by positivity)
        linarith only [h2, h4, hmul_η]
      have hk_ok : ∀ q : S, 0 < u q → k_rep * M_desc + L_desc * M_step ≤ x q := by
        intro q hq
        have h1 : (k_rep : ℝ) * (M_desc : ℝ) + (L_desc : ℝ) * (M_step : ℝ) ≤ (x q : ℝ) := by
          have := hu_heavy q hq; linarith
        exact_mod_cast h1
      obtain ⟨hfw_all, hres_all⟩ := hrep_work k_rep hk_ok
      set w_all : List N.R := (List.replicate k_rep w_word).flatten with hw_all_def
      set y : S → ℕ := fun q => x q - k_rep * u q with hy_def
      -- (1) Reset-deletion bound: `RD.D y ≤ RD.D x / 2`!
      have hDy_half : RD.D y ≤ RD.D x / 2 := by
        have ht_ge : 4 * ((d : ℝ) + 2) / η ≤ t := by
          have hR_ge_t : (4 * ((d : ℝ) + 2) / η) ^ (1 / θ) ≤ R := by
            have hthr : (4 * ((d : ℝ) + 2) / η) ^ (1 / θ) + 2 ≤ R_thr :=
              le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
            linarith
          have hpow := Real.rpow_le_rpow (by positivity) hR_ge_t hθ_pos.le
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hθ_pos.ne', Real.rpow_one] at hpow
          exact hpow
        have hdel_half : ∀ (z : S → ℕ) (q : S), totalMass z ≤ N_tot →
            (η / 2) * (N_tot : ℝ) ≤ (z q : ℝ) → 1 ≤ z q →
            RD.E (Function.update z q (z q - 1)) ≤ (1 / 2) * RD.E z := by
          intro z q hzN hzlo hz1
          have h1 := RD.hdel z hzN q hz1
          refine h1.trans (mul_le_mul_of_nonneg_right ?_ (RD.hE_pos z).le)
          rw [div_le_iff₀ (mul_pos ht_pos (by exact_mod_cast hz1))]
          have h2 := mul_le_mul ht_ge hzlo (by positivity) (by positivity)
          have heq : (4 * ((d : ℝ) + 2) / η) * ((η / 2) * (N_tot : ℝ)) = 2 * ((d : ℝ) + 2) * (N_tot : ℝ) := by
            field_simp [hη_pos.ne']; ring
          linarith
        have hEy_le : RD.E y ≤ (1 / 2 : ℝ) ^ (totalMass (fun q => k_rep * u q)) * RD.E x := by
          refine E_delete_all_le RD.hE_pos (by norm_num) hdel_half x (fun q => k_rep * u q)
            ((hmem_U x).mp hx_mem).1 ?_ ?_
          · intro q
            by_cases hq : u q = 0
            · simp [hq]
            · have h1 := hk_ok q (Nat.pos_of_ne_zero hq)
              have h2 : k_rep * u q ≤ k_rep * M_desc := Nat.mul_le_mul_left k_rep (hu_le q)
              omega
          · intro q hqpos
            have huq : 0 < u q := by by_contra h0; push Not at h0; simp [Nat.eq_zero_of_le_zero h0] at hqpos
            have h1 : k_rep * u q ≤ x q := by
              have := hk_ok q huq; have := Nat.mul_le_mul_left k_rep (hu_le q); omega
            rw [Nat.cast_sub h1, Nat.cast_mul k_rep (u q)]
            have h2 : (k_rep : ℝ) * (u q : ℝ) ≤ (k_rep : ℝ) * (M_desc : ℝ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hu_le q) (Nat.cast_nonneg _)
            have h3 := hu_heavy q huq
            have hLM_nn : 0 ≤ (L_desc : ℝ) * (M_step : ℝ) := by positivity
            linarith only [hk_budget, h2, h3, hLM_nn]
        have hmass_ku : k_rep ≤ totalMass (fun q => k_rep * u q) := by
          unfold totalMass
          have h1 : k_rep * u q_u ≤ ∑ q : S, k_rep * u q :=
            Finset.single_le_sum (f := fun q => k_rep * u q) (fun _ _ => Nat.zero_le _)
              (Finset.mem_univ q_u)
          have h2 : k_rep ≤ k_rep * u q_u := Nat.le_mul_of_pos_right k_rep hqu_ge1
          exact le_trans h2 h1
        have hpow_le : (1 / 2 : ℝ) ^ (totalMass (fun q => k_rep * u q)) ≤ (1 / 2 : ℝ) ^ k_rep :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hmass_ku
        have hU_card_le : (U.card : ℝ) + 1 ≤ 2 * ((N_tot : ℝ) + 1) ^ d := by
          have h1 : U.card ≤ Ball.card := Finset.card_filter_le _ _
          have h2 : Ball.card ≤ (N_tot + 1) ^ d := card_totalMass_le N_tot
          have h3 : (U.card : ℝ) ≤ ((N_tot : ℝ) + 1) ^ d := by exact_mod_cast le_trans h1 h2
          have h4 : (1 : ℝ) ≤ ((N_tot : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
          linarith
        have hhalf_k : P_N * ((U.card : ℝ) + 1) * (1 / 2 : ℝ) ^ k_rep ≤ 1 / 2 := by
          have hprod_le : P_N * ((U.card : ℝ) + 1) ≤ 2 * C_poly * ((N_tot : ℝ) + 1) ^ (deg_poly + d) := by
            rw [hPN_def, pow_add]
            have := mul_le_mul_of_nonneg_left hU_card_le hPN_pos.le
            rw [hPN_def] at this; linarith
          have h2pow : 4 * C_poly * ((N_tot : ℝ) + 1) ^ (deg_poly + d) ≤ (2 : ℝ) ^ k_rep := by
            rw [← Real.log_le_log_iff (by positivity) (by positivity)]
            rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
            have hlog_N1 : Real.log ((N_tot : ℝ) + 1) ≤ 2 * Real.log (N_tot : ℝ) := by
              have hN2 : (2 : ℝ) ≤ (N_tot : ℝ) := by linarith only [hN_ge_R, hR_ge2]
              have hsq : (N_tot : ℝ) + 1 ≤ (N_tot : ℝ) ^ 2 := by
                have := mul_le_mul_of_nonneg_right hN2 hN_pos.le
                linarith only [this, hN2]
              calc Real.log ((N_tot : ℝ) + 1) ≤ Real.log ((N_tot : ℝ) ^ 2) := Real.log_le_log (by linarith) hsq
                _ = 2 * Real.log (N_tot : ℝ) := by rw [Real.log_pow]; ring
            have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hK_mul : (2 * (deg_poly + d + 2 : ℝ) + Real.log (4 * C_poly)) ≤ K_rep * Real.log 2 := by
              rw [hK_rep_def, add_mul, div_mul_cancel₀ _ hlog2_pos.ne']
              linarith
            have hk_mul : (K_rep * Real.log 2) * Real.log (N_tot : ℝ) ≤ (k_rep : ℝ) * Real.log 2 := by
              have := mul_le_mul_of_nonneg_right hk_rep_ge hlog2_pos.le
              linarith
            have hlogC4_nn : 0 ≤ Real.log (4 * C_poly) := Real.log_nonneg (by linarith)
            have h1 : Real.log (4 * C_poly) ≤ Real.log (4 * C_poly) * Real.log (N_tot : ℝ) := by
              have := mul_le_mul_of_nonneg_left hlogN_ge1 hlogC4_nn; linarith only [this]
            have h2 : ((deg_poly + d : ℕ) : ℝ) * Real.log ((N_tot : ℝ) + 1) ≤
                2 * (deg_poly + d + 2 : ℝ) * Real.log (N_tot : ℝ) := by
              have hdd : ((deg_poly + d : ℕ) : ℝ) ≤ (deg_poly + d + 2 : ℝ) := by push_cast; linarith
              have ha := mul_le_mul_of_nonneg_left hlog_N1 (Nat.cast_nonneg (α := ℝ) (deg_poly + d))
              have hb' := mul_le_mul_of_nonneg_right hdd (show 0 ≤ 2 * Real.log (N_tot : ℝ) by linarith only [hlogN_ge1])
              linarith only [ha, hb']
            have h3 := mul_le_mul_of_nonneg_right hK_mul (show 0 ≤ Real.log (N_tot : ℝ) by linarith only [hlogN_ge1])
            linarith only [h1, h2, h3, hk_mul]
          have hinv : (1 / 2 : ℝ) ^ k_rep = 1 / (2 : ℝ) ^ k_rep := by rw [one_div_pow]
          rw [hinv, mul_one_div, div_le_iff₀ (by positivity)]
          linarith
        have hy_mass : totalMass y ≤ N_tot := by
          refine le_trans ?_ ((hmem_U x).mp hx_mem).1
          unfold totalMass; exact Finset.sum_le_sum fun q _ => Nat.sub_le _ _
        calc RD.D y ≤ P_N * RD.E y := RD.hD_hi y hy_mass
          _ ≤ P_N * ((1 / 2 : ℝ) ^ k_rep * RD.E x) :=
              mul_le_mul_of_nonneg_left (hEy_le.trans (mul_le_mul_of_nonneg_right hpow_le (RD.hE_pos x).le)) hPN_pos.le
          _ ≤ P_N * ((1 / 2 : ℝ) ^ k_rep * (((U.card : ℝ) + 1) * RD.D x)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEx_upper (by positivity)) hPN_pos.le
          _ = (P_N * ((U.card : ℝ) + 1) * (1 / 2 : ℝ) ^ k_rep) * RD.D x := by ring
          _ ≤ (1 / 2) * RD.D x := mul_le_mul_of_nonneg_right hhalf_k (RD.hD_pos x).le
          _ = RD.D x / 2 := by ring
      -- (2) Telescoping variation along `w_all` gives a lower bound on `∑' z, p z * G z`!
      set lam_lo : ℝ := κ_min / ((N_tot : ℝ) + 1) ^ q_max with hlam_lo_def
      set exit_hi : ℝ := C_exit * (2 * (N_tot : ℝ) + 1) ^ (q_max + 1) + 1 with hexit_hi_def
      have hlam_lo_pos : 0 < lam_lo := div_pos hκ_min_pos (by positivity)
      set exit_hi' : ℝ := max lam_lo exit_hi with hexit_hi'_def
      have hexit_hi'_pos : 0 < exit_hi' := lt_of_lt_of_le hlam_lo_pos (le_max_left _ _)
      have hB'_ge1 : 1 ≤ exit_hi' / lam_lo := (one_le_div hlam_lo_pos).mpr (le_max_left _ _)
      have hrates_all : ∀ (pre : List N.R) (r : N.R) (suf : List N.R),
          w_all = pre ++ r :: suf →
          let z := applyWordAll N pre x
          lam_lo ≤ N.stochasticMassActionRate κV z r ∧
          N.exitRate κV (N.fireCount z r) + α ≤ exit_hi' := by
        intro pre r suf hw_eq z
        -- Extract `FireableAll N pre x` and `N.Enabled z r` from `hfw_all`!
        have hfw_pre : FireableAll N pre x ∧ N.Enabled z r := by
          have hsplit : ∀ (w₁ w₂ : List N.R) (u₀ : S → ℕ), FireableAll N (w₁ ++ w₂) u₀ →
              FireableAll N w₁ u₀ ∧ FireableAll N w₂ (applyWordAll N w₁ u₀) := by
            intro w₁
            induction w₁ with
            | nil => intro w₂ u₀ h; exact ⟨trivial, h⟩
            | cons r₁ w₁' ih₁ =>
                intro w₂ u₀ ⟨hen₁, hfw₁⟩
                obtain ⟨ha, hb⟩ := ih₁ w₂ (N.fireCount u₀ r₁) hfw₁
                exact ⟨⟨hen₁, ha⟩, hb⟩
          rw [hw_eq] at hfw_all
          obtain ⟨ha, ⟨hen_r, _⟩⟩ := hsplit pre (r :: suf) x hfw_all
          exact ⟨ha, hen_r⟩
        constructor
        · -- Lower bound `lam_lo ≤ stochasticMassActionRate κV z r`
          rw [N.stochasticRate_volumeScale κ hV z r]
          unfold densRate
          have hprod_ge : (1 / V) ^ (N.srcMol r) ≤
              ∏ q : S, ((z q).descFactorial ((N.reaction r).source q) : ℝ) /
                V ^ ((N.reaction r).source q) := by
            unfold srcMol
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => ?_
            rw [one_div_pow]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact_mod_cast Nat.descFactorial_pos.mpr (hfw_pre.2 q)
          have h1V_le : (1 / ((N_tot : ℝ) + 1)) ^ q_max ≤ (1 / V) ^ (N.srcMol r) := by
            have hV_le : V ≤ (N_tot : ℝ) + 1 := by
              have hM1 : (1 : ℝ) ≤ M_hi := le_max_left _ _
              have := mul_le_mul_of_nonneg_right hM1 hV.le
              linarith only [this, hN_ge_2MV, hV]
            have h1 : 1 / ((N_tot : ℝ) + 1) ≤ 1 / V :=
              one_div_le_one_div_of_le hV hV_le
            calc (1 / ((N_tot : ℝ) + 1)) ^ q_max
                ≤ (1 / ((N_tot : ℝ) + 1)) ^ (N.srcMol r) :=
                  pow_le_pow_of_le_one (by positivity) (div_le_one_of_le₀ (by linarith) (by linarith)) (hmol_le r)
              _ ≤ (1 / V) ^ (N.srcMol r) := pow_le_pow_left₀ (by positivity) h1 _
          calc lam_lo = κ_min * (1 / ((N_tot : ℝ) + 1)) ^ q_max := by rw [hlam_lo_def, one_div_pow]; ring
            _ ≤ V * (κ.k r * ∏ q : S, ((z q).descFactorial ((N.reaction r).source q) : ℝ) /
                  V ^ ((N.reaction r).source q)) := by
                have hkr := hκ_min_le r
                have h2 : κ_min * (1 / ((N_tot : ℝ) + 1)) ^ q_max ≤
                    κ.k r * ∏ q : S, ((z q).descFactorial ((N.reaction r).source q) : ℝ) /
                      V ^ ((N.reaction r).source q) :=
                  mul_le_mul hkr (h1V_le.trans hprod_ge) (by positivity) (κ.positive r).le
                have h3 : 1 * (κ_min * (1 / ((N_tot : ℝ) + 1)) ^ q_max) ≤
                    V * (κ.k r * ∏ q : S, ((z q).descFactorial ((N.reaction r).source q) : ℝ) /
                      V ^ ((N.reaction r).source q)) :=
                  mul_le_mul hV1 h2 (by positivity) (by linarith only [hV1])
                linarith only [h3]
        · -- Upper bound `exitRate κV (fireCount z r) + α ≤ exit_hi'`
          refine le_trans ?_ (le_max_right lam_lo exit_hi)
          -- Mass of `fireCount z r` is at most `totalMass x + (L_desc + 1) * q_mol ≤ 2 * N_tot`!
          have hpre_mass : totalMass (N.fireCount z r) ≤ 2 * N_tot := by
            have hstep_m : ∀ (w' : List N.R) (u₀ : S → ℕ), FireableAll N w' u₀ →
                totalMass (applyWordAll N w' u₀) ≤ totalMass u₀ + w'.length * q_mol := by
              intro w'
              induction w' with
              | nil => intro u₀ _; simp [applyWordAll]
              | cons r' w'' ih'' =>
                  intro u₀ ⟨hen', hfw'⟩
                  have h1 := ih'' (N.fireCount u₀ r') hfw'
                  have h2 := hq_mol_mass u₀ r' hen'
                  simp only [applyWordAll, List.length_cons, Nat.add_mul, one_mul]
                  omega
            obtain ⟨j_rep, pre', hj_le, hpre'_len, hpre_eq⟩ :=
              prefix_replicate_flatten w_word k_rep pre (r :: suf) hw_eq
            have hj_ok : ∀ q : S, 0 < u q → j_rep * M_desc + L_desc * M_step ≤ x q := fun q hq => by
              have h1 := hk_ok q hq
              have h2 := Nat.mul_le_mul_right M_desc hj_le
              omega
            obtain ⟨hfw_j, hres_j⟩ := hrep_work j_rep hj_ok
            have hsplit_app : ∀ (w₁ w₂ : List N.R) (u₀ : S → ℕ), FireableAll N (w₁ ++ w₂) u₀ →
                FireableAll N w₂ (applyWordAll N w₁ u₀) ∧
                  applyWordAll N (w₁ ++ w₂) u₀ = applyWordAll N w₂ (applyWordAll N w₁ u₀) := by
              intro w₁; induction w₁ with
              | nil => intro w₂ u₀ h; exact ⟨h, rfl⟩
              | cons r₁ w₁' ih₁ =>
                  intro w₂ u₀ ⟨_, hfw₁⟩; exact ih₁ w₂ (N.fireCount u₀ r₁) hfw₁
            have hfw_pre_rw : FireableAll N ((List.replicate j_rep w_word).flatten ++ pre') x := by
              rw [← hpre_eq]; exact hfw_pre.1
            obtain ⟨hfw_pre', happ_eq⟩ := hsplit_app _ pre' x hfw_pre_rw
            have hz_eq : z = applyWordAll N pre' (fun q => x q - j_rep * u q) := by
              dsimp [z]; rw [hpre_eq, happ_eq, hres_j]
            have hm_z : totalMass z ≤ totalMass (fun q => x q - j_rep * u q) + pre'.length * q_mol := by
              rw [hz_eq]; exact hstep_m pre' _ (hres_j ▸ hfw_pre')
            have hm_xj : totalMass (fun q => x q - j_rep * u q) ≤ totalMass x :=
              Finset.sum_le_sum fun q _ => Nat.sub_le _ _
            have hm_fire := hq_mol_mass z r hfw_pre.2
            have hL_q_le : (L_desc + 1) * q_mol ≤ N_tot := by
              have h1 : 16 * ((L_desc + 1 : ℕ) : ℝ) * (q_mol : ℝ) + 16 ≤ R_thr :=
                le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
                  (le_max_right _ _)))
              have h2 : (((L_desc + 1) * q_mol : ℕ) : ℝ) ≤ (N_tot : ℝ) := by
                push_cast at h1 ⊢
                have hnn : 0 ≤ ((L_desc : ℝ) + 1) * (q_mol : ℝ) := by positivity
                linarith only [h1, hN_ge_R, hR_ge_thr, hnn]
              exact_mod_cast h2
            have hxN := ((hmem_U x).mp hx_mem).1
            have hpre'_le : pre'.length * q_mol ≤ L_desc * q_mol :=
              Nat.mul_le_mul_right q_mol (le_trans hpre'_len hw_len)
            have hsum_q : L_desc * q_mol + q_mol = (L_desc + 1) * q_mol := by ring
            omega
          -- Bound `exitRate κV (fireCount z r) + α ≤ exit_hi`
          have hexit_le : N.exitRate κV (N.fireCount z r) ≤
              C_exit * (2 * (N_tot : ℝ) + 1) ^ (q_max + 1) := by
            unfold exitRate
            calc ∑ s : N.R, N.stochasticMassActionRate κV (N.fireCount z r) s
                = ∑ s : N.R, V * N.densRate κ V s (N.fireCount z r) :=
                  Finset.sum_congr rfl fun s _ => N.stochasticRate_volumeScale κ hV _ s
              _ ≤ ∑ s : N.R, V * (κ.k s * (2 * (N_tot : ℝ) + 1) ^ q_max) := by
                  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ hV.le
                  unfold densRate
                  refine mul_le_mul_of_nonneg_left ?_ (κ.positive s).le
                  have hprod : ∏ q : S, ((N.fireCount z r q).descFactorial ((N.reaction s).source q) : ℝ) /
                      V ^ ((N.reaction s).source q) ≤ (2 * (N_tot : ℝ) + 1) ^ (N.srcMol s) := by
                    unfold srcMol
                    rw [← Finset.prod_pow_eq_pow_sum]
                    refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun q _ => ?_
                    have hq_le : (N.fireCount z r q : ℝ) ≤ 2 * (N_tot : ℝ) + 1 := by
                      have h1 : N.fireCount z r q ≤ totalMass (N.fireCount z r) :=
                        Finset.single_le_sum (f := fun s' => N.fireCount z r s')
                          (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
                      have h2 : (N.fireCount z r q : ℝ) ≤ 2 * (N_tot : ℝ) := by
                        exact_mod_cast le_trans h1 hpre_mass
                      linarith
                    have hdf : ((N.fireCount z r q).descFactorial ((N.reaction s).source q) : ℝ) ≤
                        (N.fireCount z r q : ℝ) ^ ((N.reaction s).source q) := by
                      exact_mod_cast Nat.descFactorial_le_pow _ _
                    have hVpow : (1 : ℝ) ≤ V ^ ((N.reaction s).source q) := one_le_pow₀ hV1
                    calc ((N.fireCount z r q).descFactorial ((N.reaction s).source q) : ℝ) /
                          V ^ ((N.reaction s).source q)
                        ≤ ((N.fireCount z r q).descFactorial ((N.reaction s).source q) : ℝ) :=
                          div_le_self (Nat.cast_nonneg _) hVpow
                      _ ≤ (N.fireCount z r q : ℝ) ^ ((N.reaction s).source q) := hdf
                      _ ≤ (2 * (N_tot : ℝ) + 1) ^ ((N.reaction s).source q) :=
                          pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
                  exact hprod.trans (pow_le_pow_right₀ (by linarith) (hmol_le s))
              _ = V * (∑ s : N.R, κ.k s) * (2 * (N_tot : ℝ) + 1) ^ q_max := by
                  rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
              _ ≤ (2 * (N_tot : ℝ) + 1) * C_exit * (2 * (N_tot : ℝ) + 1) ^ q_max := by
                  have hV_le : V ≤ 2 * (N_tot : ℝ) + 1 := by
                    have hM1 : (1 : ℝ) ≤ M_hi := le_max_left _ _
                    have := mul_le_mul_of_nonneg_right hM1 hV.le
                    linarith only [this, hN_ge_2MV, hV]
                  have hC_le : ∑ s : N.R, κ.k s ≤ C_exit := by linarith [hC_exit_def]
                  have h1 := mul_le_mul hV_le hC_le
                    (Finset.sum_nonneg fun s _ => (κ.positive s).le) (by linarith)
                  exact mul_le_mul_of_nonneg_right h1 (by positivity)
              _ = C_exit * (2 * (N_tot : ℝ) + 1) ^ (q_max + 1) := by rw [pow_succ']; ring
          rw [hexit_hi_def]; linarith [hα1]
      -- Apply `exists_large_variation_step` to `w_all`!
      obtain ⟨z_star, hz_star⟩ := exists_large_variation_step N κV hα0 hb F lam_lo exit_hi'
        hlam_lo_pos hexit_hi'_pos hB'_ge1 w_all x hfw_all hrates_all
      rw [hres_all] at hz_star
      have hFx_Fy : RD.D x / 2 ≤ F x - F y := by
        have hFx : F x = RD.D x := by
          have := (hmem_U x).mp hx_mem
          simp only [F, this.1, ↓reduceIte, min_eq_left this.2.le]
        have hFy : F y ≤ RD.D y := by
          have hy_m : totalMass y ≤ N_tot := le_trans
            (Finset.sum_le_sum fun q _ => Nat.sub_le _ _) ((hmem_U x).mp hx_mem).1
          simp only [F, hy_m, ↓reduceIte]; exact min_le_left _ _
        linarith [hDy_half]
      -- Combine `hz_star` with `hvar_upper` to get `√N_tot < C_big_log * (log N_tot)^2`, contradicting `hN_log_thr`!
      have hGz_le_tsum : p z_star * G z_star ≤ ∑' z, p z * G z :=
        hs_G.le_tsum z_star fun z _ => mul_nonneg (hb.1 z)
          (Finset.sum_nonneg fun r _ => mul_nonneg (N.stochasticMassActionRate_nonneg κV z r) (abs_nonneg _))
      have hcontra_ineq :
          w * (RD.D x / 2) * (p x * lam_lo) * ρ ≤
            ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
              (P_N * V * ((U.card : ℝ) + 1) * Z) := by
        have h1 : (RD.D x / 2) * (p x * lam_lo) ≤
            ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) * (p z_star * G z_star) :=
          le_trans (mul_le_mul_of_nonneg_right hFx_Fy (by positivity)) hz_star
        have h2 : ρ * (p z_star * G z_star) ≤ (P_N * V / w) * ((U.card : ℝ) + 1) * Z := by
          have ha := le_trans (mul_le_mul_of_nonneg_left hGz_le_tsum hρ_pos.le) hvar_upper
          have hb' := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right RD.hlam_hi (add_nonneg (Nat.cast_nonneg (α := ℝ) U.card) zero_le_one)) hZ_pos.le
          exact ha.trans hb'
        have h3 := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        have h4 := mul_le_mul_of_nonneg_left h2
          (mul_nonneg (Nat.cast_nonneg (α := ℝ) w_all.length)
            (pow_nonneg (div_nonneg hexit_hi'_pos.le hlam_lo_pos.le) w_all.length))
        have h5 : ρ * ((RD.D x / 2) * (p x * lam_lo)) ≤
            ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) * ((P_N * V / w) * ((U.card : ℝ) + 1) * Z) :=
          le_trans h3 (by linarith)
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (Real.sqrt (N_tot : ℝ))).le
        have hrhs : w * (((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
            ((P_N * V / w) * ((U.card : ℝ) + 1) * Z)) =
            ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
              (P_N * V * ((U.card : ℝ) + 1) * Z) := by
          have hw_ne : w ≠ 0 := (Real.exp_pos (Real.sqrt (N_tot : ℝ))).ne'
          calc w * (((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
                ((P_N * V / w) * ((U.card : ℝ) + 1) * Z))
              = ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
                  ((w * (P_N * V / w)) * ((U.card : ℝ) + 1) * Z) := by ring
            _ = ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
                  (P_N * V * ((U.card : ℝ) + 1) * Z) := by rw [mul_div_cancel₀ _ hw_ne]
        linarith
      -- Cancel `Z = p x * RD.D x > 0` and take logs!
      have hcancel : w ≤
          (2 * (w_all.length : ℝ) / (ρ * lam_lo)) *
            (exit_hi' / lam_lo) ^ w_all.length * (P_N * V * ((U.card : ℝ) + 1)) := by
        have hlhs : w * (RD.D x / 2) * (p x * lam_lo) * ρ = Z * (w * (ρ * lam_lo / 2)) := by
          rw [hZ_def]; ring
        rw [hlhs] at hcontra_ineq
        have h1 : w * (ρ * lam_lo / 2) ≤
            ((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
              (P_N * V * ((U.card : ℝ) + 1)) := by
          have : Z * (w * (ρ * lam_lo / 2)) ≤ Z * (((w_all.length : ℝ) * (exit_hi' / lam_lo) ^ w_all.length) *
              (P_N * V * ((U.card : ℝ) + 1))) := by linarith
          exact le_of_mul_le_mul_left this hZ_pos
        have hpos : 0 < ρ * lam_lo / 2 := by positivity
        have h2 := (le_div_iff₀ hpos).mpr h1
        refine h2.trans (le_of_eq ?_)
        rw [div_div_eq_mul_div]; ring
      -- Bound the log of RHS by `C_big_log * (log N_tot)^2 < √N_tot` (wait: strictly `<` by using `C_big_log`!)
      have hw_len_pos : 1 ≤ w_all.length := by
        by_contra h0
        have hnil : w_all = [] := List.eq_nil_of_length_eq_zero (by omega)
        rw [hnil] at hres_all
        have hxq := congrFun hres_all q_u
        simp only [applyWordAll, y] at hxq
        have hku : 1 ≤ k_rep * u q_u := Nat.mul_pos hk_rep_pos hqu_ge1
        have hle := hk_ok q_u hqu_ge1
        have := Nat.mul_le_mul_left k_rep (hu_le q_u)
        omega
      have hwall_le : (w_all.length : ℝ) ≤ (L_desc : ℝ) * (K_rep * Real.log (N_tot : ℝ) + 1) := by
        have h1 : w_all.length ≤ k_rep * L_desc := by
          rw [hw_all_def, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
          exact Nat.mul_le_mul_left k_rep hw_len
        have h2 : (w_all.length : ℝ) ≤ (k_rep : ℝ) * (L_desc : ℝ) := by exact_mod_cast h1
        have h3 := mul_le_mul_of_nonneg_right hk_rep_lt.le (Nat.cast_nonneg (α := ℝ) L_desc)
        linarith only [h2, h3]
      have hlog_w : Real.sqrt (N_tot : ℝ) < C_big_log * (Real.log (N_tot : ℝ)) ^ 2 := by
        have hV_le : V ≤ (N_tot : ℝ) + 1 := by
          have hM1 : (1 : ℝ) ≤ M_hi := le_max_left _ _
          have := mul_le_mul_of_nonneg_right hM1 hV.le
          linarith only [this, hN_ge_2MV, hV]
        have hU_le : (U.card : ℝ) + 1 ≤ 2 * ((N_tot : ℝ) + 1) ^ d := by
          have h1 : U.card ≤ Ball.card := Finset.card_filter_le _ _
          have h2 : Ball.card ≤ (N_tot + 1) ^ d := card_totalMass_le N_tot
          have h3 : (U.card : ℝ) ≤ ((N_tot : ℝ) + 1) ^ d := by exact_mod_cast le_trans h1 h2
          have h4 : (1 : ℝ) ≤ ((N_tot : ℝ) + 1) ^ d := one_le_pow₀ (by linarith)
          linarith
        exact log_cancel_lt_C_big_log_sq (exit_hi' := exit_hi')
          (by linarith only [hN_ge_R, hR_ge2]) hlogN_ge1 hlogN1_le_N hV hV_le
          hρ_pos hκ_min_pos hC_exit_ge1 hC_poly1 hK_rep_ge2
          hlam_lo_def (hexit_hi'_def.trans (by rw [hexit_hi_def])) hPN_def
          (Nat.cast_nonneg _) hU_le hw_len_pos hwall_le hdeg_all_def
          hcancel
      have hN_thr : C_big_log * (Real.log (N_tot : ℝ)) ^ 2 ≤ Real.sqrt (N_tot : ℝ) := by
        apply hN_log_thr
        have hthr : N_log_thr ≤ R_thr :=
          le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
            (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))
        linarith
      linarith
    -- Now `totalMass x ≤ N_tot / 8`! Apply `hfinish`!
    refine hfinish ?_
    have hx_le_N : totalMass x ≤ N_tot := by omega
    have hDx_le : RD.D x ≤ P_N * (C_base * t) ^ (N_tot / 8) := by
      have h1 := (RD.hD_hi x hx_le_N).trans (mul_le_mul_of_nonneg_left (RD.hE_hi x hx_le_N) hPN_pos.le)
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ hPN_pos.le)
      have hCt1 : 1 ≤ C_base * t :=
        one_le_mul_of_one_le_of_one_le hC_base1 (Real.one_le_rpow (by linarith) hθ_pos.le)
      exact pow_le_pow_right₀ hCt1 hx_small
    have hZ_le_Dx : Z ≤ RD.D x := by
      rw [hZ_def]
      have := mul_le_mul_of_nonneg_right hpx_le1 (RD.hD_pos x).le
      linarith only [this]
    have hw_ge1 : 1 ≤ w := Real.one_le_exp (Real.sqrt_nonneg _)
    calc Z ≤ P_N * (C_base * t) ^ (N_tot / 8) := hZ_le_Dx.trans hDx_le
      _ ≤ (w * P_N) * (P_N * (C_base * t) ^ (N_tot / 8)) := by
          have hwP : 1 ≤ w * P_N := one_le_mul_of_one_le_of_one_le hw_ge1 hPN_ge1
          have := mul_le_mul_of_nonneg_right hwP (show 0 ≤ P_N * (C_base * t) ^ (N_tot / 8) by positivity)
          linarith only [this]
      _ = w * P_N ^ 2 * (C_base * t) ^ (N_tot / 8) := by ring

/-! ### Corollaries: exponential upper tail and exit-rate summability -/

/-- Elementary polynomial-vs-exponential bound: for any `r : ℕ` and `k ≥ 8 * (r + 1)^2`,
`(k + 1)^r * exp(-k) ≤ exp(-k / 2)`. -/
private lemma pow_mul_exp_neg_le {r k : ℕ} (hk : 8 * (r + 1) ^ 2 ≤ k) :
    ((k : ℝ) + 1) ^ r * Real.exp (-(k : ℝ)) ≤ Real.exp (-(k : ℝ) / 2) := by
  have hk_r : (8 * (r + 1 : ℝ) ^ 2) ≤ (k : ℝ) := by exact_mod_cast hk
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  set u : ℝ := (k : ℝ) / (2 * ((r : ℝ) + 1)) with hu_def
  have hu_nn : 0 ≤ u := by positivity
  have h1 : (k : ℝ) + 1 ≤ Real.exp u := by
    have hsq := Real.sum_le_exp_of_nonneg hu_nn 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
      Nat.cast_ofNat] at hsq
    have hu_sq : (k : ℝ) ≤ u ^ 2 / 2 := by
      rw [hu_def, div_pow, div_div]
      rw [le_div_iff₀ (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hk_r (Nat.cast_nonneg (α := ℝ) k)
      linarith only [hmul]
    linarith only [hsq, hu_sq, hu_nn]
  have h2 : ((k : ℝ) + 1) ^ r ≤ Real.exp ((k : ℝ) / 2) := by
    calc ((k : ℝ) + 1) ^ r ≤ (Real.exp u) ^ r := pow_le_pow_left₀ (by positivity) h1 r
      _ = Real.exp ((r : ℝ) * u) := (Real.exp_nat_mul u r).symm
      _ ≤ Real.exp ((k : ℝ) / 2) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hu_def]
          have hru : (r : ℝ) * ((k : ℝ) / (2 * ((r : ℝ) + 1))) ≤
              ((r : ℝ) + 1) * ((k : ℝ) / (2 * ((r : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          have heq : ((r : ℝ) + 1) * ((k : ℝ) / (2 * ((r : ℝ) + 1))) = (k : ℝ) / 2 := by
            field_simp [hr1_pos.ne']
          linarith only [hru, heq]
  calc ((k : ℝ) + 1) ^ r * Real.exp (-(k : ℝ))
      ≤ Real.exp ((k : ℝ) / 2) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (-(k : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Summing a nonnegative function `f : (S → ℕ) → ℝ` over all states via its total-mass fibers. -/
private lemma summable_of_level_bound {f : (S → ℕ) → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    {g : ℕ → ℝ} (hg : Summable g)
    (hbound : ∀ k : ℕ, ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun n => totalMass n = k),
      f n ≤ g k) :
    Summable f ∧ ∑' n, f n ≤ ∑' k, g k := by
  have hmem_level : ∀ n : S → ℕ,
      n ∈ (Fintype.piFinset fun _ : S => Finset.range (totalMass n + 1)).filter (fun z => totalMass z = totalMass n) := by
    intro n
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_true]
    intro q
    have hq : n q ≤ totalMass n :=
      Finset.single_le_sum (f := fun s => n s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  have hfin : ∀ F : Finset (S → ℕ), ∑ n ∈ F, f n ≤ ∑' k, g k := by
    intro F
    set K : ℕ := F.sup totalMass
    have hsub : F ⊆ (Finset.range (K + 1)).biUnion fun k =>
        (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k) := by
      intro n hn
      refine Finset.mem_biUnion.mpr ⟨totalMass n, Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hn)), hmem_level n⟩
    have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ)
        (fun k => (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k)) := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro z hzi hzj
      simp only [Finset.mem_filter] at hzi hzj
      exact hij (hzi.2.symm.trans hzj.2)
    calc ∑ n ∈ F, f n
        ≤ ∑ n ∈ (Finset.range (K + 1)).biUnion (fun k =>
            (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k)), f n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => hf_nn _
      _ = ∑ k ∈ Finset.range (K + 1),
            ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k), f n :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Finset.range (K + 1), g k := Finset.sum_le_sum fun k _ => hbound k
      _ ≤ ∑' k, g k := hg.sum_le_tsum (Finset.range (K + 1)) fun k _ =>
          le_trans (Finset.sum_nonneg fun _ _ => hf_nn _) (hbound k)
  have hsum : Summable f := summable_of_sum_le (fun n => hf_nn n) hfin
  exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩

/-- **Exponential upper tail (Steps F + G combined, uniform in `0 ≤ α ≤ 1`)**:
under `ResetRowsHypothesis N κ`, for any weakly reversible network `N` and any `M ≥ M_hi'`,
`V ≥ V_hi'`, every normalized `α`-discounted balanced law (`0 ≤ α ≤ 1`) supported on `ReachPos (o V)`
satisfies `∑' n, (if M * V < (totalMass n : ℝ) then p n else 0) ≤ Real.exp (-(M / 4) * V)`. -/
theorem upper_tail_of_resetRows
    (N : Network S) [Nonempty S] (hWR : N.WeaklyReversible)
    (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q : S, Tendsto (fun V => (o V q : ℝ) / V) atTop (𝓝 (xstar q)))
    (hRR : ResetRowsHypothesis N κ) :
    ∃ M_hi' V_hi' : ℝ, 1 ≤ M_hi' ∧ 1 ≤ V_hi' ∧
      ∀ (V : ℝ) (hV : 0 < V), V_hi' ≤ V →
      ∀ (M : ℝ), M_hi' ≤ M →
      ∀ (α : ℝ), 0 ≤ α → α ≤ 1 →
      ∀ (p : (S → ℕ) → ℝ),
        HasSum p 1 →
        (∀ n, ¬(N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
        IsDiscountedBalanced N (N.volumeScale κ V hV) (o V) α p →
        ∑' n : S → ℕ, (if M * V < (totalMass n : ℝ) then p n else 0) ≤
          Real.exp (-(M / 4) * V) := by
  obtain ⟨M_hi, V_hi, hM_hi1, hV_hi1, hlevel⟩ :=
    level_bound_of_resetRows N hWR κ hRR o xstar hxstar ho
  set d : ℕ := Fintype.card S
  set M_hi' : ℝ := max M_hi (max (8 * ((d : ℝ) + 1) ^ 2 + 1) 16)
  refine ⟨M_hi', V_hi, le_trans hM_hi1 (le_max_left _ _), hV_hi1,
    fun V hV hV_ge M hM_ge α hα0 hα1 p hpsum hpsupp hb => ?_⟩
  have hV1 : 1 ≤ V := le_trans hV_hi1 hV_ge
  have hM_hi_le : M_hi ≤ M := le_trans (le_max_left _ _) hM_ge
  have hM_d_le : 8 * ((d : ℝ) + 1) ^ 2 + 1 ≤ M :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_ge
  have hM_16 : 16 ≤ M := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hM_ge
  set K0 : ℕ := ⌈M * V⌉₊
  have hK0_ge : M * V ≤ (K0 : ℝ) := Nat.le_ceil _
  set q_geom : ℝ := Real.exp (-(1 / 2 : ℝ))
  have hq_nn : 0 ≤ q_geom := (Real.exp_pos _).le
  have hq_lt1 : q_geom < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hgeom : Summable (fun k : ℕ => if K0 ≤ k then q_geom ^ k else 0) := by
    refine Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
      (fun k => by split_ifs; exact le_rfl; exact pow_nonneg hq_nn k)
      (summable_geometric_of_lt_one hq_nn hq_lt1)
  have hbound_k : ∀ k : ℕ,
      ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
        (if M * V < (totalMass n : ℝ) then p n else 0) ≤
      (if K0 ≤ k then q_geom ^ k else 0) := by
    intro k
    by_cases hk : M * V < (k : ℝ)
    · have hk_ge_K0 : K0 ≤ k := Nat.ceil_le.mpr hk.le
      rw [ite_eq_left_iff.mpr fun h => absurd hk_ge_K0 h]
      have hk_MV : M_hi * V ≤ (k : ℝ) := by
        have := mul_le_mul_of_nonneg_right hM_hi_le hV.le
        linarith only [hk, this]
      have hk_d : 8 * (d + 1) ^ 2 ≤ k := by
        have h1 : 8 * ((d : ℝ) + 1) ^ 2 ≤ (k : ℝ) := by
          have := mul_le_mul hM_d_le hV1 (by norm_num) (by positivity)
          linarith only [hk, this]
        exact_mod_cast h1
      have hcard : ((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
          (fun z => totalMass z = k)).card ≤ (k + 1) ^ d := by
        calc _ ≤ ((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
              (fun z => totalMass z ≤ k)).card :=
              Finset.card_le_card fun z hz => by
                simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, le_of_eq hz.2⟩
          _ ≤ (k + 1) ^ d := card_totalMass_le k
      calc ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
            (if M * V < (totalMass n : ℝ) then p n else 0)
          ≤ ∑ _n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
              Real.exp (-(k : ℝ)) := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hzm : totalMass z = k := (Finset.mem_filter.mp hz).2
            rw [hzm, ite_eq_left_iff.mpr fun h => absurd hk h]
            have := hlevel V hV hV_ge α hα0 hα1 p hpsum hpsupp hb z (by rwa [hzm])
            rwa [hzm] at this
        _ = (((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
              (fun z => totalMass z = k)).card : ℝ) * Real.exp (-(k : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((k : ℝ) + 1) ^ d * Real.exp (-(k : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact_mod_cast hcard
        _ ≤ Real.exp (-(k : ℝ) / 2) := pow_mul_exp_neg_le hk_d
        _ = q_geom ^ k := by
            rw [← Real.exp_nat_mul]; congr 1; ring
    · have hsum0 : ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
          (if M * V < (totalMass n : ℝ) then p n else 0) = 0 := by
        refine Finset.sum_eq_zero fun z hz => ?_
        rw [(Finset.mem_filter.mp hz).2, ite_eq_right_iff.mpr fun h => absurd h hk]
      rw [hsum0]
      split_ifs <;> positivity
  have htsum_le := (summable_of_level_bound
    (f := fun n => if M * V < (totalMass n : ℝ) then p n else 0)
    (fun n => by split_ifs; exact hb.1 n; exact le_rfl) hgeom hbound_k).2
  refine htsum_le.trans ?_
  -- Evaluate the geometric tail `∑' k, if K0 ≤ k then q_geom^k else 0 = q_geom^K0 / (1 - q_geom)`
  have hgeom_tail : HasSum (fun k : ℕ => if K0 ≤ k then q_geom ^ k else 0)
      (q_geom ^ K0 * (1 - q_geom)⁻¹) := by
    rw [← hasSum_nat_add_iff' K0]
    have hzero : ∑ i ∈ Finset.range K0, (if K0 ≤ i then q_geom ^ i else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [ite_eq_right_iff]; intro h; have := Finset.mem_range.mp hi; omega
    rw [hzero, sub_zero]
    have hfun : (fun j : ℕ => if K0 ≤ j + K0 then q_geom ^ (j + K0) else 0) =
        fun j : ℕ => q_geom ^ K0 * q_geom ^ j := by
      ext j
      rw [ite_eq_left_iff.mpr (fun h => absurd (Nat.le_add_left K0 j) h), pow_add, mul_comm]
    rw [hfun]
    exact (hasSum_geometric_of_lt_one hq_nn hq_lt1).mul_left (q_geom ^ K0)
  rw [hgeom_tail.tsum_eq]
  have hq_le_23 : q_geom ≤ 2 / 3 := by
    have h1 : (3 : ℝ) / 2 ≤ Real.exp (1 / 2 : ℝ) := by
      have := Real.add_one_le_exp (1 / 2 : ℝ); linarith
    have h2 : q_geom * Real.exp (1 / 2 : ℝ) = 1 := by
      dsimp only [q_geom]; rw [← Real.exp_add]; norm_num
    have h3 : q_geom * ((3 : ℝ) / 2) ≤ 1 := by
      calc q_geom * ((3 : ℝ) / 2) ≤ q_geom * Real.exp (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 hq_nn
        _ = 1 := h2
    linarith
  have hinv_le3 : (1 - q_geom)⁻¹ ≤ 3 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    linarith
  have hqK0_le : q_geom ^ K0 ≤ Real.exp (-(M * V) / 2) := by
    dsimp only [q_geom]
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by linarith only [hK0_ge])
  have h3_le_exp : (3 : ℝ) ≤ Real.exp ((M / 4) * V) := by
    have hMV : 16 ≤ M * V := by
      have := mul_le_mul hM_16 hV1 (by norm_num) (by linarith)
      linarith only [this]
    have := Real.add_one_le_exp ((M / 4) * V)
    linarith only [this, hMV]
  calc q_geom ^ K0 * (1 - q_geom)⁻¹
      ≤ Real.exp (-(M * V) / 2) * 3 := mul_le_mul hqK0_le hinv_le3 (by positivity) (Real.exp_pos _).le
    _ ≤ Real.exp (-(M * V) / 2) * Real.exp ((M / 4) * V) :=
        mul_le_mul_of_nonneg_left h3_le_exp (Real.exp_pos _).le
    _ = Real.exp (-(M / 4) * V) := by rw [← Real.exp_add]; congr 1; ring

/-- Any nonnegative measure `p` with exponential level decay `p n ≤ exp (-totalMass n)` above some
cutoff `M_0` has finite total exit rate `Summable (fun n => p n * N.exitRate κ' n)`. -/
theorem summable_exitRate_of_level_bound
    (N : Network S) (κ' : N.RateConstants)
    (p : (S → ℕ) → ℝ) (hp_nn : ∀ n, 0 ≤ p n)
    {M_0 : ℝ} (hdecay : ∀ n, M_0 ≤ (totalMass n : ℝ) → p n ≤ Real.exp (-(totalMass n : ℝ))) :
    Summable (fun n => p n * N.exitRate κ' n) := by
  set d : ℕ := Fintype.card S
  set q_max : ℕ := Finset.univ.sup (fun r : N.R => N.srcMol r)
  set C_exit : ℝ := ∑ r : N.R, κ'.k r
  have hC_nn : 0 ≤ C_exit := Finset.sum_nonneg fun r _ => (κ'.positive r).le
  have hexit_poly : ∀ n : S → ℕ, N.exitRate κ' n ≤ C_exit * ((totalMass n : ℝ) + 1) ^ q_max := by
    intro n
    unfold exitRate
    calc ∑ r : N.R, N.stochasticMassActionRate κ' n r
        ≤ ∑ r : N.R, κ'.k r * ((totalMass n : ℝ) + 1) ^ q_max := by
          refine Finset.sum_le_sum fun r _ => ?_
          unfold stochasticMassActionRate
          refine mul_le_mul_of_nonneg_left ?_ (κ'.positive r).le
          have hprod : ∏ q : S, ((n q).descFactorial ((N.reaction r).source q) : ℝ) ≤
              ((totalMass n : ℝ) + 1) ^ (N.srcMol r) := by
            unfold srcMol
            rw [← Finset.prod_pow_eq_pow_sum]
            refine Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun q _ => ?_
            have hq_le : (n q : ℝ) ≤ (totalMass n : ℝ) + 1 := by
              have h1 : n q ≤ totalMass n :=
                Finset.single_le_sum (f := fun s => n s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
              have h2 : (n q : ℝ) ≤ (totalMass n : ℝ) := by exact_mod_cast h1
              linarith
            calc ((n q).descFactorial ((N.reaction r).source q) : ℝ)
                ≤ (n q : ℝ) ^ ((N.reaction r).source q) := by exact_mod_cast Nat.descFactorial_le_pow _ _
              _ ≤ ((totalMass n : ℝ) + 1) ^ ((N.reaction r).source q) :=
                  pow_le_pow_left₀ (Nat.cast_nonneg _) hq_le _
          exact hprod.trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (totalMass n)])
            (Finset.le_sup (f := fun r' : N.R => N.srcMol r') (Finset.mem_univ r)))
      _ = C_exit * ((totalMass n : ℝ) + 1) ^ q_max := by rw [← Finset.sum_mul]
  set K_cut : ℕ := max (⌈max M_0 0⌉₊) (8 * (d + q_max + 1) ^ 2)
  set g : ℕ → ℝ := fun k =>
    if k < K_cut then
      ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
        p n * N.exitRate κ' n
    else C_exit * Real.exp (-(k : ℝ) / 2)
  have hg_sum : Summable g := by
    have hgeom : Summable (fun k : ℕ => C_exit * Real.exp (-(k : ℝ) / 2)) := by
      have : (fun k : ℕ => C_exit * Real.exp (-(k : ℝ) / 2)) =
          fun k : ℕ => C_exit * (Real.exp (-(1 / 2 : ℝ))) ^ k := by
        ext k; congr 1; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this]
      exact (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by norm_num))).mul_left _
    refine (summable_congr_cofinite ?_).mpr hgeom
    rw [Filter.EventuallyEq, Filter.eventually_cofinite]
    refine (Set.finite_lt_nat K_cut).subset fun k hk => ?_
    simp only [Set.mem_ofPred_eq, g] at hk
    by_contra hge
    exact hk (ite_eq_right_iff.mpr fun h => absurd h hge)
  refine (summable_of_level_bound
    (fun n => mul_nonneg (hp_nn n) (Finset.sum_nonneg fun r _ => N.stochasticMassActionRate_nonneg κ' n r))
    hg_sum fun k => ?_).1
  dsimp only [g]
  split_ifs with hlt
  · exact le_rfl
  · push Not at hlt
    have hk_M0 : M_0 ≤ (k : ℝ) := by
      have h1 : ⌈max M_0 0⌉₊ ≤ k := le_trans (le_max_left _ _) hlt
      have h2 : max M_0 0 ≤ (k : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
      exact le_trans (le_max_left _ _) h2
    have hk_dq : 8 * (d + q_max + 1) ^ 2 ≤ k := le_trans (le_max_right _ _) hlt
    have hcard : ((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
        (fun z => totalMass z = k)).card ≤ (k + 1) ^ d := by
      calc _ ≤ ((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
            (fun z => totalMass z ≤ k)).card :=
            Finset.card_le_card fun z hz => by
              simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, le_of_eq hz.2⟩
        _ ≤ (k + 1) ^ d := card_totalMass_le k
    calc ∑ n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
          p n * N.exitRate κ' n
        ≤ ∑ _n ∈ (Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter (fun z => totalMass z = k),
            Real.exp (-(k : ℝ)) * (C_exit * ((k : ℝ) + 1) ^ q_max) := by
          refine Finset.sum_le_sum fun z hz => ?_
          have hzm : totalMass z = k := (Finset.mem_filter.mp hz).2
          have hpz : p z ≤ Real.exp (-(k : ℝ)) := by
            have := hdecay z (by rwa [hzm]); rwa [hzm] at this
          have hex : N.exitRate κ' z ≤ C_exit * ((k : ℝ) + 1) ^ q_max := by
            have := hexit_poly z; rwa [hzm] at this
          exact mul_le_mul hpz hex (Finset.sum_nonneg fun r _ => N.stochasticMassActionRate_nonneg κ' z r)
            (Real.exp_pos _).le
      _ = (((Fintype.piFinset fun _ : S => Finset.range (k + 1)).filter
            (fun z => totalMass z = k)).card : ℝ) * (Real.exp (-(k : ℝ)) * (C_exit * ((k : ℝ) + 1) ^ q_max)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ d * (Real.exp (-(k : ℝ)) * (C_exit * ((k : ℝ) + 1) ^ q_max)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = C_exit * (((k : ℝ) + 1) ^ (d + q_max) * Real.exp (-(k : ℝ))) := by
          rw [pow_add]; ring
      _ ≤ C_exit * Real.exp (-(k : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hk_dq) hC_nn

end CRNT.Network.StationaryPermanence
