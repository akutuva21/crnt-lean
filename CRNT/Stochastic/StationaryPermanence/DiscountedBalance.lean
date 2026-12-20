/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRNT.Stochastic.MinimalSemigroupStationary
import CRNT.Stochastic.MinimalSemigroupErgodicInfinite
import CRNT.Stochastic.ProductFormErgodic
import CRNT.Stochastic.StationaryPermanence.BoundedBoxExclusion
import CRNT.Stochastic.StationaryPermanence.StationaryUpper

/-!
# Discounted Balance, Existence/Uniqueness, and General Stationary Permanence (Step H)

Constructs normalized `α`-discounted balanced laws `p_α` for every `0 < α ≤ 1` via killed
finite-box uniformization and the reset-row non-loss test (`HasSum p_α 1`), passes to the limit
`α ↓ 0` using the uniform exponential upper tail (`upper_tail_of_resetRows`), verifies finite
total exit rate (`summable_exitRate_of_level_bound`) and minimal-semigroup invariance
(`tsum_mul_transition_of_cmeStationary`), deduces classwise non-explosion and uniqueness via
`invariant_unique`, and combines `bounded_box_boundary_exclusion` with `upper_tail_of_resetRows`
to establish `Target N κ` for any weakly reversible network satisfying `ResetRowsHypothesis N κ`.
-/

open Filter Topology

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [Fintype S] [DecidableEq S]

/-! ### Part 1: Compactness extraction on `[0, 1]^(S → ℕ)` -/

omit [DecidableEq S] in
/-- Any sequence of `[0, 1]`-valued functions on the countable state space `S → ℕ` has a
pointwise convergent subsequence. -/
private lemma exists_pointwise_subseq (p_seq : ℕ → (S → ℕ) → ℝ)
    (h0 : ∀ k n, 0 ≤ p_seq k n) (h1 : ∀ k n, p_seq k n ≤ 1) :
    ∃ (p : (S → ℕ) → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      (∀ n, 0 ≤ p n) ∧ (∀ n, p n ≤ 1) ∧
      ∀ n, Tendsto (fun j => p_seq (φ j) n) atTop (𝓝 (p n)) := by
  have hcomp : IsCompact (Set.univ.pi fun _ : S → ℕ => Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hmem : ∀ k, p_seq k ∈ Set.univ.pi fun _ : S → ℕ => Set.Icc (0 : ℝ) 1 :=
    fun k n _ => ⟨h0 k n, h1 k n⟩
  obtain ⟨p, hp_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.isSeqCompact hmem
  refine ⟨p, φ, hφ_mono, fun n => (hp_mem n trivial).1, fun n => (hp_mem n trivial).2, fun n => ?_⟩
  exact (tendsto_pi_nhds.mp hφ_lim) n

/-! ### Part 2: Killed finite-box uniformization → discounted-balanced sub-probability -/

/-- For any network `N`, rate constants `κ`, anchor `o₀`, and `0 < α ≤ 1`, there exists a
nonnegative sub-probability `p` (`∑' n, p n ≤ 1`) supported on `ReachPos o₀` satisfying
`IsDiscountedBalanced N κ o₀ α p`. -/
theorem exists_discounted_balanced_subprob
    (N : Network S) (κ : N.RateConstants) (o₀ : S → ℕ)
    {α : ℝ} (hα_pos : 0 < α) :
    ∃ p : (S → ℕ) → ℝ,
      Summable p ∧ (∑' n, p n) ≤ 1 ∧
      (∀ n, ¬ (N.jumpSystem κ).ReachPos o₀ n → p n = 0) ∧
      IsDiscountedBalanced N κ o₀ α p := by
  -- Mass bound `q_mol` so every predecessor of a state with `totalMass m ≤ K - q_mol` lies in `B_K`.
  set q_mol : ℕ := Finset.univ.sup (fun r : N.R => N.srcMol r + ∑ q : S, (N.reaction r).target q)
  have hpred_mass : ∀ (m : S → ℕ) (r : N.R), (∀ q, (N.reaction r).target q ≤ m q) →
      totalMass (N.predCount m r) ≤ totalMass m + q_mol := by
    intro m r _
    have h1 : totalMass (N.predCount m r) ≤ totalMass m + N.srcMol r := by
      unfold totalMass predCount srcMol
      calc ∑ q : S, (m q - (N.reaction r).target q + (N.reaction r).source q)
          ≤ ∑ q : S, (m q + (N.reaction r).source q) :=
            Finset.sum_le_sum fun q _ => Nat.add_le_add_right (Nat.sub_le _ _) _
        _ = (∑ q : S, m q) + ∑ q : S, (N.reaction r).source q := Finset.sum_add_distrib
    have h2 : N.srcMol r ≤ q_mol :=
      le_trans (Nat.le_add_right _ _)
        (Finset.le_sup (f := fun r' : N.R => N.srcMol r' + ∑ q : S, (N.reaction r').target q) (Finset.mem_univ r))
    omega
  -- For each `K : ℕ`, build the finite-box killed resolvent `p_K` on `B_K = {n | totalMass n ≤ K + totalMass o₀}`.
  have hbox : ∀ K : ℕ, ∃ pK : (S → ℕ) → ℝ,
      (∀ n, 0 ≤ pK n) ∧
      (∀ n, pK n ≤ 1) ∧
      (∀ F : Finset (S → ℕ), ∑ n ∈ F, pK n ≤ 1) ∧
      (∀ n, ¬ (N.jumpSystem κ).ReachPos o₀ n → pK n = 0) ∧
      (∀ m, totalMass m + q_mol ≤ K + totalMass o₀ →
        (∑ r : N.R, N.cmeInflow κ pK m r) + (if m = o₀ then α else 0) =
          pK m * (N.exitRate κ m + α)) := by
    intro K
    set R_K : ℕ := K + totalMass o₀
    set B_K : Finset (S → ℕ) :=
      (Fintype.piFinset fun _ : S => Finset.range (R_K + 1)).filter (fun n => totalMass n ≤ R_K)
    have hmem_BK : ∀ n : S → ℕ, n ∈ B_K ↔ totalMass n ≤ R_K := by
      intro n
      simp only [B_K, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
      intro hle q
      have hq : n q ≤ totalMass n :=
        Finset.single_le_sum (f := fun s => n s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      omega
    have ho_mem : o₀ ∈ B_K := (hmem_BK o₀).mpr (Nat.le_add_left _ _)
    set Λ : ℝ := 1 + α + ∑ n ∈ B_K, N.exitRate κ n
    have hΛ_pos : 0 < Λ := by
      have hsum_nn : 0 ≤ ∑ n ∈ B_K, N.exitRate κ n :=
        Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun r _ => N.stochasticMassActionRate_nonneg κ n r
      linarith
    have hexit_lt : ∀ n ∈ B_K, N.exitRate κ n + α < Λ := by
      intro n hn
      have hle : N.exitRate κ n ≤ ∑ z ∈ B_K, N.exitRate κ z :=
        Finset.single_le_sum (f := fun z => N.exitRate κ z)
          (fun z _ => Finset.sum_nonneg fun r _ => N.stochasticMassActionRate_nonneg κ z r) hn
      linarith
    have hα_lt_Λ : α < Λ := by
      have hsum_nn : 0 ≤ ∑ n ∈ B_K, N.exitRate κ n :=
        Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun r _ => N.stochasticMassActionRate_nonneg κ n r
      linarith
    -- Killed uniformized sub-Markov kernel `U` on `B_K × B_K`
    let U : (S → ℕ) → (S → ℕ) → ℝ := fun n m =>
      if n ∈ B_K ∧ m ∈ B_K then
        (if n = m then 1 - (N.exitRate κ n + α) / Λ else 0) +
        (∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ
      else 0
    have hU_nn : ∀ n m, 0 ≤ U n m := by
      intro n m
      dsimp only [U]
      split_ifs with hnm heq
      · have h1 : (N.exitRate κ n + α) / Λ ≤ 1 := (div_le_one hΛ_pos).mpr (hexit_lt n hnm.1).le
        have h2 : 0 ≤ (∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ :=
          div_nonneg (Finset.sum_nonneg fun r _ => by split_ifs; exact N.stochasticMassActionRate_nonneg κ n r; exact le_rfl) hΛ_pos.le
        linarith
      · exact add_nonneg le_rfl (div_nonneg (Finset.sum_nonneg fun r _ => by
          split_ifs; exact N.stochasticMassActionRate_nonneg κ n r; exact le_rfl) hΛ_pos.le)
      · exact le_rfl
    have hU_reach : ∀ n m, 0 < U n m → (N.jumpSystem κ).ReachPos n m := by
      intro n m hpos
      dsimp only [U] at hpos
      split_ifs at hpos with hnm heq
      · subst heq; exact Relation.ReflTransGen.refl
      · rw [zero_add, div_pos_iff_of_pos_right hΛ_pos] at hpos
        have hex_r : ∃ r : N.R, 0 < (if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) := by
          by_contra hall; push Not at hall
          linarith [Finset.sum_nonpos fun r (_ : r ∈ Finset.univ) => hall r]
        obtain ⟨r, hrpos⟩ := hex_r
        split_ifs at hrpos with hfire
        · have hen : N.Enabled n r := by
            by_contra hdis
            exact hrpos.ne' (N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hdis)
          have heq_next : m = (N.jumpSystem κ).next r n := by
            rw [← hfire, N.fireCount_of_enabled hen]; rfl
          exact Relation.ReflTransGen.single ⟨r, hrpos, heq_next⟩
        · exact absurd hrpos (lt_irrefl _)
      · exact absurd hpos (lt_irrefl _)
    have hU_row : ∀ n ∈ B_K, ∑ m ∈ B_K, U n m ≤ 1 - α / Λ := by
      intro n hn
      have h1 : ∑ m ∈ B_K, U n m =
          (1 - (N.exitRate κ n + α) / Λ) +
          (∑ m ∈ B_K, ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ := by
        have hcongr : ∑ m ∈ B_K, U n m =
            ∑ m ∈ B_K, ((if n = m then 1 - (N.exitRate κ n + α) / Λ else 0) +
              (∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ) :=
          Finset.sum_congr rfl fun m hm => by dsimp only [U]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hn, hm⟩ h]
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_ite_eq B_K n,
          ite_eq_left_iff.mpr fun h => absurd hn h, ← Finset.sum_div]
      rw [h1]
      have h2 : ∑ m ∈ B_K, (∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) ≤
          N.exitRate κ n := by
        rw [Finset.sum_comm]
        unfold exitRate
        refine Finset.sum_le_sum fun r _ => ?_
        have hite : (∑ m ∈ B_K, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) =
            if N.fireCount n r ∈ B_K then N.stochasticMassActionRate κ n r else 0 := by
          rw [Finset.sum_ite_eq]
        rw [hite]
        split_ifs
        · exact le_rfl
        · exact N.stochasticMassActionRate_nonneg κ n r
      have h3 := div_le_div_of_nonneg_right h2 hΛ_pos.le
      rw [add_div] at *
      linarith
    -- Iterate `μ_j`: `μ 0 = δ_{o₀}`, `μ (j+1) m = ∑ n ∈ B_K, μ j n * U n m`
    let μ : ℕ → (S → ℕ) → ℝ := Nat.rec
      (fun m => if m = o₀ then 1 else 0)
      (fun _ prev m => ∑ n ∈ B_K, prev n * U n m)
    have hμ_nn : ∀ j m, 0 ≤ μ j m := by
      intro j
      induction j with
      | zero => intro m; change 0 ≤ (if m = o₀ then (1 : ℝ) else 0); split_ifs <;> norm_num
      | succ j ih =>
          intro m; exact Finset.sum_nonneg fun n _ => mul_nonneg (ih n) (hU_nn n m)
    have hμ_supp_BK : ∀ j m, m ∉ B_K → μ j m = 0 := by
      intro j
      induction j with
      | zero =>
          intro m hm; change (if m = o₀ then (1 : ℝ) else 0) = 0
          rw [ite_eq_right_iff]; intro h; exact absurd (h ▸ ho_mem) hm
      | succ j _ =>
          intro m hm
          refine Finset.sum_eq_zero fun n _ => ?_
          have hU0 : U n m = 0 := by dsimp only [U]; rw [ite_eq_right_iff]; intro h; exact absurd h.2 hm
          rw [hU0, mul_zero]
    have hμ_reach : ∀ j m, ¬ (N.jumpSystem κ).ReachPos o₀ m → μ j m = 0 := by
      intro j
      induction j with
      | zero =>
          intro m hnr; change (if m = o₀ then (1 : ℝ) else 0) = 0
          rw [ite_eq_right_iff]; intro h; exact absurd (h ▸ Relation.ReflTransGen.refl) hnr
      | succ j ih =>
          intro m hnr
          refine Finset.sum_eq_zero fun n _ => ?_
          by_cases hreach_n : (N.jumpSystem κ).ReachPos o₀ n
          · have hU0 : U n m = 0 := by
              by_contra hne
              have hpos : 0 < U n m := lt_of_le_of_ne (hU_nn n m) (Ne.symm hne)
              exact hnr (hreach_n.trans (hU_reach n m hpos))
            rw [hU0, mul_zero]
          · change μ j n * U n m = 0
            rw [ih n hreach_n, zero_mul]
    set q_contr : ℝ := 1 - α / Λ
    have hq_nn : 0 ≤ q_contr := by
      have : α / Λ ≤ 1 := (div_le_one hΛ_pos).mpr hα_lt_Λ.le
      linarith
    have hq_lt1 : q_contr < 1 := by
      have : 0 < α / Λ := div_pos hα_pos hΛ_pos
      linarith
    have hμ_mass : ∀ j, ∑ m ∈ B_K, μ j m ≤ q_contr ^ j := by
      intro j
      induction j with
      | zero =>
          have h0 : ∑ m ∈ B_K, μ 0 m = ∑ m ∈ B_K, (if m = o₀ then (1 : ℝ) else 0) := rfl
          rw [h0, pow_zero, Finset.sum_ite_eq' B_K o₀, ite_eq_left_iff.mpr fun h => absurd ho_mem h]
      | succ j ih =>
          calc ∑ m ∈ B_K, ∑ n ∈ B_K, μ j n * U n m
              = ∑ n ∈ B_K, μ j n * ∑ m ∈ B_K, U n m := by
                rw [Finset.sum_comm]
                exact Finset.sum_congr rfl fun n _ => (Finset.mul_sum _ _ _).symm
            _ ≤ ∑ n ∈ B_K, μ j n * q_contr :=
                Finset.sum_le_sum fun n hn => mul_le_mul_of_nonneg_left (hU_row n hn) (hμ_nn j n)
            _ = (∑ n ∈ B_K, μ j n) * q_contr := (Finset.sum_mul _ _ _).symm
            _ ≤ q_contr ^ j * q_contr := mul_le_mul_of_nonneg_right ih hq_nn
            _ = q_contr ^ (j + 1) := (pow_succ q_contr j).symm
    have hμ_le_pow : ∀ j m, μ j m ≤ q_contr ^ j := by
      intro j m
      by_cases hm : m ∈ B_K
      · exact le_trans (Finset.single_le_sum (f := fun z => μ j z) (fun z _ => hμ_nn j z) hm) (hμ_mass j)
      · rw [hμ_supp_BK j m hm]; exact pow_nonneg hq_nn j
    have hμ_summable : ∀ m, Summable (fun j : ℕ => μ j m) := fun m =>
      Summable.of_nonneg_of_le (fun j => hμ_nn j m) (fun j => hμ_le_pow j m)
        (summable_geometric_of_lt_one hq_nn hq_lt1)
    -- Define `pK m = (α / Λ) * ∑' j, μ j m`
    let pK : (S → ℕ) → ℝ := fun m => (α / Λ) * ∑' j : ℕ, μ j m
    have hpK_nn : ∀ m, 0 ≤ pK m := fun m =>
      mul_nonneg (div_nonneg hα_pos.le hΛ_pos.le) (tsum_nonneg fun j => hμ_nn j m)
    have hpK_BK : ∀ m, m ∉ B_K → pK m = 0 := fun m hm => by
      dsimp only [pK]; simp [hμ_supp_BK _ m hm]
    have hpK_sum_BK : ∑ m ∈ B_K, pK m ≤ 1 := by
      have h1 : ∑ m ∈ B_K, ∑' j : ℕ, μ j m = ∑' j : ℕ, ∑ m ∈ B_K, μ j m :=
        (Summable.tsum_finsetSum fun m _ => hμ_summable m).symm
      have hsum_mass : Summable (fun j : ℕ => ∑ m ∈ B_K, μ j m) :=
        Summable.of_nonneg_of_le (fun j => Finset.sum_nonneg fun m _ => hμ_nn j m) hμ_mass
          (summable_geometric_of_lt_one hq_nn hq_lt1)
      calc ∑ m ∈ B_K, pK m
          = (α / Λ) * ∑ m ∈ B_K, ∑' j : ℕ, μ j m := (Finset.mul_sum _ _ _).symm
        _ = (α / Λ) * ∑' j : ℕ, ∑ m ∈ B_K, μ j m := by rw [h1]
        _ ≤ (α / Λ) * ∑' j : ℕ, q_contr ^ j :=
            mul_le_mul_of_nonneg_left (hsum_mass.tsum_le_tsum hμ_mass
              (summable_geometric_of_lt_one hq_nn hq_lt1)) (div_nonneg hα_pos.le hΛ_pos.le)
        _ = (α / Λ) * (1 - q_contr)⁻¹ := by rw [tsum_geometric_of_lt_one hq_nn hq_lt1]
        _ = 1 := by
            have h1q : 1 - q_contr = α / Λ := by dsimp only [q_contr]; ring
            rw [h1q, mul_inv_cancel₀ (div_pos hα_pos hΛ_pos).ne']
    have hpK_fin : ∀ F : Finset (S → ℕ), ∑ m ∈ F, pK m ≤ 1 := by
      intro F
      calc ∑ m ∈ F, pK m
          = ∑ m ∈ F ∩ B_K, pK m := by
            refine (Finset.sum_subset Finset.inter_subset_left fun m _ hnot => ?_).symm
            exact hpK_BK m fun hB => hnot (Finset.mem_inter.mpr ⟨‹_›, hB⟩)
        _ ≤ ∑ m ∈ B_K, pK m := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun m _ _ => hpK_nn m
        _ ≤ 1 := hpK_sum_BK
    refine ⟨pK, hpK_nn, fun m => ?_, hpK_fin, fun m hnr => ?_, fun m hm_int => ?_⟩
    · have := hpK_fin {m}; simpa using this
    · dsimp only [pK]; simp [hμ_reach _ m hnr]
    · -- Exact balance at interior state `m` (`totalMass m + q_mol ≤ R_K`)
      have hm_BK : m ∈ B_K := (hmem_BK m).mpr (by omega)
      have hshift : (∑' j : ℕ, μ j m) = (if m = o₀ then 1 else 0) + ∑' j : ℕ, μ (j + 1) m :=
        (hμ_summable m).tsum_eq_zero_add
      have hstep_sum : (∑' j : ℕ, μ (j + 1) m) = ∑ n ∈ B_K, (∑' j : ℕ, μ j n) * U n m := by
        have h1 : (fun j : ℕ => μ (j + 1) m) = fun j : ℕ => ∑ n ∈ B_K, μ j n * U n m := rfl
        rw [h1, Summable.tsum_finsetSum (fun n _ => (hμ_summable n).mul_right (U n m))]
        exact Finset.sum_congr rfl fun n _ => tsum_mul_right
      have hfixed : pK m = (α / Λ) * (if m = o₀ then 1 else 0) + ∑ n ∈ B_K, pK n * U n m := by
        dsimp only [pK]
        rw [hshift, hstep_sum, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun n _ => by ring
      have hU_exp : ∑ n ∈ B_K, pK n * U n m =
          pK m * (1 - (N.exitRate κ m + α) / Λ) +
          (∑ n ∈ B_K, pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ := by
        have hcongr : ∑ n ∈ B_K, pK n * U n m =
            ∑ n ∈ B_K, (pK n * (if n = m then 1 - (N.exitRate κ n + α) / Λ else 0) +
              (pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ) :=
          Finset.sum_congr rfl fun n hn => by
            dsimp only [U]
            rw [ite_eq_left_iff.mpr fun h => absurd ⟨hn, hm_BK⟩ h, mul_add, mul_div_assoc']
        rw [hcongr, Finset.sum_add_distrib, ← Finset.sum_div]
        congr 1
        calc ∑ n ∈ B_K, pK n * (if n = m then 1 - (N.exitRate κ n + α) / Λ else 0)
            = ∑ n ∈ B_K, if n = m then pK n * (1 - (N.exitRate κ n + α) / Λ) else 0 :=
              Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
          _ = pK m * (1 - (N.exitRate κ m + α) / Λ) := by
              rw [Finset.sum_ite_eq' B_K m, ite_eq_left_iff.mpr fun h => absurd hm_BK h]
      rw [hU_exp] at hfixed
      have hmul_Λ : pK m * (N.exitRate κ m + α) =
          (if m = o₀ then α else 0) +
          ∑ n ∈ B_K, pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0 := by
        have h := congrArg (fun x => x * Λ) hfixed
        have hΛne : Λ ≠ 0 := hΛ_pos.ne'
        have h1 : ((α / Λ) * (if m = o₀ then 1 else 0) +
            (pK m * (1 - (N.exitRate κ m + α) / Λ) +
            (∑ n ∈ B_K, pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) / Λ)) * Λ =
            (if m = o₀ then α else 0) + pK m * Λ - pK m * (N.exitRate κ m + α) +
            ∑ n ∈ B_K, pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0 := by
          have hite_α : α * (if m = o₀ then (1 : ℝ) else 0) = if m = o₀ then α else 0 := by split_ifs <;> ring
          field_simp [hΛne]; linarith [hite_α]
        linarith
      -- Rewrite the inflow sum using `cmeInflow` and `predCount` (every predecessor is in `B_K`)
      have hinflow : (∑ n ∈ B_K, pK n * ∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0) =
          ∑ r : N.R, N.cmeInflow κ pK m r := by
        calc ∑ n ∈ B_K, pK n * (∑ r : N.R, if N.fireCount n r = m then N.stochasticMassActionRate κ n r else 0)
            = ∑ n ∈ B_K, ∑ r : N.R, if N.fireCount n r = m then pK n * N.stochasticMassActionRate κ n r else 0 := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
          _ = ∑ r : N.R, ∑ n ∈ B_K, if N.fireCount n r = m then pK n * N.stochasticMassActionRate κ n r else 0 :=
              Finset.sum_comm
          _ = ∑ r : N.R, N.cmeInflow κ pK m r := by
              refine Finset.sum_congr rfl fun r _ => ?_
              unfold cmeInflow
              by_cases hprec : ∀ q, (N.reaction r).target q ≤ m q
              · rw [ite_eq_left_iff.mpr fun h => absurd hprec h]
                have hpred_BK : N.predCount m r ∈ B_K :=
                  (hmem_BK _).mpr (le_trans (hpred_mass m r hprec) hm_int)
                rw [Finset.sum_eq_single (N.predCount m r)]
                · rw [ite_eq_left_iff.mpr fun h => absurd (N.fireCount_predCount hprec) h]
                · intro n _ hne
                  split_ifs with hfire
                  · by_cases hen : N.Enabled n r
                    · exfalso; exact hne (by
                        rw [← hfire]; exact (N.predCount_fireCount hen).symm)
                    · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hen, mul_zero]
                  · rfl
                · intro hnot; exact absurd hpred_BK hnot
              · rw [ite_eq_right_iff.mpr fun h => absurd h hprec]
                refine Finset.sum_eq_zero fun n _ => ?_
                split_ifs with hfire
                · by_cases hen : N.Enabled n r
                  · exfalso
                    have : ∀ q, (N.reaction r).target q ≤ N.fireCount n r q := N.target_le_fireCount hen
                    rw [hfire] at this; exact hprec this
                  · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hen, mul_zero]
                · rfl
      linarith
  choose pK hpK_nn hpK_le1 hpK_fin hpK_reach hpK_bal using hbox
  obtain ⟨p, φ, hφ_mono, hp_nn, _, hp_lim⟩ := exists_pointwise_subseq pK hpK_nn hpK_le1
  have hp_fin : ∀ F : Finset (S → ℕ), ∑ n ∈ F, p n ≤ 1 := by
    intro F
    have hlim : Tendsto (fun j => ∑ n ∈ F, pK (φ j) n) atTop (𝓝 (∑ n ∈ F, p n)) :=
      tendsto_finsetSum F fun n _ => hp_lim n
    exact le_of_tendsto' hlim fun j => hpK_fin (φ j) F
  have hp_sum : Summable p := summable_of_sum_le hp_nn hp_fin
  refine ⟨p, hp_sum, hp_sum.tsum_le_of_sum_le hp_fin, fun n hnr => ?_, hp_nn, fun m => ?_⟩
  · exact tendsto_nhds_unique (hp_lim n)
      (by simp only [hpK_reach _ n hnr]; exact tendsto_const_nhds)
  · have hlhs : Tendsto (fun j => (∑ r : N.R, N.cmeInflow κ (pK (φ j)) m r) + (if m = o₀ then α else 0))
        atTop (𝓝 ((∑ r : N.R, N.cmeInflow κ p m r) + (if m = o₀ then α else 0))) := by
      refine (tendsto_finsetSum Finset.univ fun r _ => ?_).add tendsto_const_nhds
      unfold cmeInflow
      by_cases hprec : ∀ q, (N.reaction r).target q ≤ m q
      · simp only [ite_eq_left_iff.mpr (fun h => absurd hprec h)]
        exact (hp_lim (N.predCount m r)).mul_const _
      · simp only [ite_eq_right_iff.mpr (fun h => absurd h hprec)]; exact tendsto_const_nhds
    have hrhs : Tendsto (fun j => pK (φ j) m * (N.exitRate κ m + α))
        atTop (𝓝 (p m * (N.exitRate κ m + α))) :=
      (hp_lim m).mul_const _
    have hev : ∀ᶠ j in atTop,
        (∑ r : N.R, N.cmeInflow κ (pK (φ j)) m r) + (if m = o₀ then α else 0) =
        pK (φ j) m * (N.exitRate κ m + α) := by
      rw [eventually_atTop]
      refine ⟨totalMass m + q_mol, fun j hj => hpK_bal (φ j) m ?_⟩
      have hφ_ge : j ≤ φ j := hφ_mono.id_le j
      omega
    exact tendsto_nhds_unique (hlhs.congr' hev) hrhs

/-! ### Part 3: Reset-row non-loss test (`HasSum p_α 1`) -/

/-- Under `ResetRowsHypothesis N κ`, any discounted-balanced sub-probability (`0 < α ≤ 1`) has
total mass `1` (no mass escapes to infinity). -/
theorem hasSum_one_of_discounted_resetRows
    (N : Network S) [Nonempty S] (κ : N.RateConstants)
    (hRR : ResetRowsHypothesis N κ)
    {V : ℝ} (hV : 0 < V) (hV1 : 1 ≤ V)
    (o₀ : S → ℕ) {α : ℝ} (hα_pos : 0 < α)
    {p : (S → ℕ) → ℝ} (hp_sum : Summable p) (hp_le1 : ∑' n, p n ≤ 1)
    (hb : IsDiscountedBalanced N (N.volumeScale κ V hV) o₀ α p) :
    HasSum p 1 := by
  set κV := N.volumeScale κ V hV
  obtain ⟨ρ, θ, R_min, C_exp, C_base, C_poly, deg_poly,
    hρ_pos, _, hθ_pos, _, hR_min2, hC_exp_nn, hC_base1, hC_poly1, hRR_data⟩ := hRR
  set q_mol : ℕ := Finset.univ.sup (fun r : N.R => N.srcMol r + ∑ q : S, (N.reaction r).target q)
  have hq_mol_mass : ∀ (z : S → ℕ) (r : N.R), N.Enabled z r →
      totalMass (N.fireCount z r) ≤ totalMass z + q_mol ∧
      totalMass z ≤ totalMass (N.fireCount z r) + q_mol := by
    intro z r hen
    have hle : N.srcMol r + (∑ q : S, (N.reaction r).target q) ≤ q_mol :=
      Finset.le_sup (f := fun r' : N.R => N.srcMol r' + ∑ q : S, (N.reaction r').target q) (Finset.mem_univ r)
    have h1 : totalMass (N.fireCount z r) ≤ totalMass z + ∑ q : S, (N.reaction r).target q := by
      rw [N.fireCount_of_enabled hen]
      unfold totalMass
      calc ∑ q : S, (z q - (N.reaction r).source q + (N.reaction r).target q)
          ≤ ∑ q : S, (z q + (N.reaction r).target q) :=
            Finset.sum_le_sum fun q _ => Nat.add_le_add_right (Nat.sub_le _ _) _
        _ = (∑ q : S, z q) + ∑ q : S, (N.reaction r).target q := Finset.sum_add_distrib
    have h2 : totalMass z ≤ totalMass (N.fireCount z r) + N.srcMol r := by
      rw [N.fireCount_of_enabled hen]
      unfold totalMass srcMol
      calc ∑ q : S, z q
          ≤ ∑ q : S, (z q - (N.reaction r).source q + (N.reaction r).target q + (N.reaction r).source q) :=
            Finset.sum_le_sum fun q _ => by have := hen q; omega
        _ = (∑ q : S, (z q - (N.reaction r).source q + (N.reaction r).target q)) +
              ∑ q : S, (N.reaction r).source q := Finset.sum_add_distrib
    omega
  -- Prove `1 - ∑' n, p n ≤ ε` for every `ε > 0` by taking `N_tot` sufficiently large.
  suffices hge1 : 1 ≤ ∑' n, p n by
    have heq : ∑' n, p n = 1 := le_antisymm hp_le1 hge1
    rw [← heq]; exact hp_sum.hasSum
  by_contra hlt; push Not at hlt
  set δ : ℝ := 1 - ∑' n, p n
  have hδ_pos : 0 < δ := by linarith
  -- Choose `N_tot : ℕ` large enough that:
  -- (a) `R_min * V ≤ N_tot`, `totalMass o₀ ≤ N_tot / 8`, `q_mol ≤ N_tot / 16`
  -- (b) `t = (N_tot / V)^θ ≥ 2`, `H = t^(7 * N_tot / 8)` dominates `RD.D z` on the collar and `RD.D o₀ / H < δ / 2`
  -- (c) `P_N * V / (α * exp (√N_tot)) < δ / 2`
  -- First get `N_poly` so `P_N * V / (α * exp (√N)) < δ / 2` and `P_N * (C_base * t)^(totalMass o₀) / H < δ / 2`.
  have hlim_lam : Tendsto (fun N : ℕ =>
      (C_poly * ((N : ℝ) + 1) ^ deg_poly * V) / (α * Real.exp (Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ (2 * deg_poly) * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * deg_poly)
    have hsqrt : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun N : ℕ => (Real.sqrt (N : ℝ)) ^ (2 * deg_poly) * Real.exp (-Real.sqrt (N : ℝ)))
        atTop (𝓝 0) := h1.comp hsqrt
    have h3 : Tendsto (fun N : ℕ => (C_poly * 2 ^ deg_poly * V / α) *
        ((Real.sqrt (N : ℝ)) ^ (2 * deg_poly) * Real.exp (-Real.sqrt (N : ℝ)))) atTop (𝓝 0) := by
      simpa using h2.const_mul (C_poly * 2 ^ deg_poly * V / α)
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN1_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by linarith
    have hpow : ((N : ℝ) + 1) ^ deg_poly ≤ 2 ^ deg_poly * (Real.sqrt (N : ℝ)) ^ (2 * deg_poly) := by
      have hsq : (Real.sqrt (N : ℝ)) ^ (2 * deg_poly) = (N : ℝ) ^ deg_poly := by
        rw [pow_mul, Real.sq_sqrt (by linarith)]
      rw [hsq, ← mul_pow]
      exact pow_le_pow_left₀ (by linarith) hN1_le deg_poly
    calc C_poly * ((N : ℝ) + 1) ^ deg_poly * V / (α * Real.exp (Real.sqrt (N : ℝ)))
        = (C_poly * V / α) * (((N : ℝ) + 1) ^ deg_poly * Real.exp (-Real.sqrt (N : ℝ))) := by
          rw [Real.exp_neg]; ring
      _ ≤ (C_poly * V / α) * ((2 ^ deg_poly * (Real.sqrt (N : ℝ)) ^ (2 * deg_poly)) * Real.exp (-Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le) (by positivity)
      _ = C_poly * 2 ^ deg_poly * V / α * ((Real.sqrt (N : ℝ)) ^ (2 * deg_poly) * Real.exp (-Real.sqrt (N : ℝ))) := by ring
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim_lam.eventually (gt_mem_nhds (half_pos hδ_pos)))
  -- Next get `N₂` so `P_N * C_base^(totalMass o₀) / 2^(N/2) < δ / 2` (when `t ≥ 2` and `7N/8 - totalMass o₀ ≥ N/2`)
  have hlim_o : Tendsto (fun N : ℕ =>
      C_poly * ((N : ℝ) + 1) ^ deg_poly * C_base ^ (totalMass o₀) * Real.exp (-(N : ℝ) / 4)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => x ^ deg_poly * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero deg_poly
    have h2 : Tendsto (fun N : ℕ => ((N : ℝ) / 4) ^ deg_poly * Real.exp (-((N : ℝ) / 4))) atTop (𝓝 0) :=
      h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_div_const (by norm_num : (0 : ℝ) < 4))
    have h3 : Tendsto (fun N : ℕ => (C_poly * 8 ^ deg_poly * C_base ^ (totalMass o₀)) *
        (((N : ℝ) / 4) ^ deg_poly * Real.exp (-((N : ℝ) / 4)))) atTop (𝓝 0) := by
      simpa using h2.const_mul (C_poly * 8 ^ deg_poly * C_base ^ (totalMass o₀))
    refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h3
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hpow : ((N : ℝ) + 1) ^ deg_poly ≤ 8 ^ deg_poly * ((N : ℝ) / 4) ^ deg_poly := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith) (by linarith) deg_poly
    have hne : -(N : ℝ) / 4 = -((N : ℝ) / 4) := by ring
    calc C_poly * ((N : ℝ) + 1) ^ deg_poly * C_base ^ (totalMass o₀) * Real.exp (-(N : ℝ) / 4)
        = C_poly * ((N : ℝ) + 1) ^ deg_poly * C_base ^ (totalMass o₀) * Real.exp (-((N : ℝ) / 4)) := by rw [hne]
      _ ≤ C_poly * (8 ^ deg_poly * ((N : ℝ) / 4) ^ deg_poly) * C_base ^ (totalMass o₀) * Real.exp (-((N : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)) (Real.exp_pos _).le
      _ = C_poly * 8 ^ deg_poly * C_base ^ (totalMass o₀) * (((N : ℝ) / 4) ^ deg_poly * Real.exp (-((N : ℝ) / 4))) := by ring
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hlim_o.eventually (gt_mem_nhds (half_pos hδ_pos)))
  -- Choose `R_big` so `θ * log R_big ≥ 32 * (C_exp + log C_poly + deg_poly + 4)` (guaranteeing collar `H ≤ RD.D z`)
  set A_c : ℝ := C_exp + Real.log C_poly + (deg_poly : ℝ) + 4
  have hA_c_pos : 0 < A_c := by
    have : 0 ≤ Real.log C_poly := Real.log_nonneg hC_poly1
    dsimp only [A_c]; linarith
  set R_big : ℝ := max R_min (max (Real.exp (32 * A_c / θ)) (Real.exp (1 / θ) + 2))
  set N_tot : ℕ := max (max N₁ N₂) (max (⌈R_big * V⌉₊) (max (16 * q_mol + 256) (8 * totalMass o₀ + 8)))
  have hN_ge_N1 : N₁ ≤ N_tot := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_ge_N2 : N₂ ≤ N_tot := le_trans (le_max_right _ _) (le_max_left _ _)
  have hN_ge_RV : R_big * V ≤ (N_tot : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _))
  have hN_ge_q : 16 * q_mol + 256 ≤ N_tot :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN_ge_o : 8 * totalMass o₀ + 8 ≤ N_tot :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hN_pos : (0 : ℝ) < (N_tot : ℝ) := by
    have : 256 ≤ N_tot := by omega
    have : (256 : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast this
    linarith
  set R : ℝ := (N_tot : ℝ) / V
  have hR_ge_big : R_big ≤ R := (le_div_iff₀ hV).mpr hN_ge_RV
  have hR_ge_Rmin : R_min ≤ R := le_trans (le_max_left _ _) hR_ge_big
  have hN_ge_RminV : R_min * V ≤ (N_tot : ℝ) := (le_div_iff₀ hV).mp hR_ge_Rmin
  have hR_ge2 : 2 ≤ R := by
    have h1 : Real.exp (1 / θ) + 2 ≤ R_big := le_trans (le_max_right _ _) (le_max_right _ _)
    linarith [Real.exp_pos (1 / θ)]
  set w : ℝ := Real.exp (Real.sqrt (N_tot : ℝ))
  obtain ⟨RD⟩ := hRR_data V hV1 N_tot hN_ge_RminV
  set t : ℝ := R ^ θ
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by linarith) θ
  have ht_ge_e : Real.exp 1 ≤ t := by
    have h1 : Real.exp (1 / θ) ≤ R := by
      have : Real.exp (1 / θ) + 2 ≤ R_big := le_trans (le_max_right _ _) (le_max_right _ _)
      linarith
    have h2 := Real.rpow_le_rpow (Real.exp_pos _).le h1 hθ_pos.le
    rw [← Real.exp_mul, one_div_mul_cancel hθ_pos.ne'] at h2
    exact h2
  have ht_ge2 : 2 ≤ t := le_trans (by have := Real.add_one_le_exp (1 : ℝ); linarith) ht_ge_e
  have hlog_t : Real.log t = θ * Real.log R := by
    rw [Real.log_rpow (by linarith)]
  have hθlogR_ge : 32 * A_c ≤ θ * Real.log R := by
    have h1 : Real.exp (32 * A_c / θ) ≤ R :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hR_ge_big
    have h2 : 32 * A_c / θ ≤ Real.log R := by
      calc 32 * A_c / θ = Real.log (Real.exp (32 * A_c / θ)) := (Real.log_exp _).symm
        _ ≤ Real.log R := Real.log_le_log (Real.exp_pos _) h1
    have h3 := mul_le_mul_of_nonneg_left h2 hθ_pos.le
    rw [mul_div_cancel₀ _ hθ_pos.ne'] at h3
    exact h3
  set P_N : ℝ := C_poly * ((N_tot : ℝ) + 1) ^ deg_poly
  have hPN_pos : 0 < P_N := by positivity
  set H : ℝ := t ^ (7 * (N_tot : ℝ) / 8)
  have hH_pos : 0 < H := Real.rpow_pos_of_pos ht_pos _
  -- Collar: `N_tot - q_mol ≤ totalMass z ≤ N_tot → H ≤ RD.D z`
  have hcollar : ∀ z : S → ℕ, N_tot - q_mol ≤ totalMass z → totalMass z ≤ N_tot → H ≤ RD.D z := by
    intro z hzlo hzhi
    have hDlo := RD.hD_lo z hzhi
    have hElo := RD.hE_lo z hzhi
    have hbound : t ^ (totalMass z) * Real.exp (-C_exp * (N_tot : ℝ)) / (w * P_N) ≤ RD.D z :=
      le_trans (div_le_div_of_nonneg_right hElo (by positivity)) hDlo
    refine le_trans ?_ hbound
    rw [← Real.log_le_log_iff hH_pos (by positivity)]
    rw [Real.log_rpow ht_pos, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
      Real.log_mul (Real.exp_pos _).ne' hPN_pos.ne', Real.log_exp, hlog_t]
    have hlog_N1 : Real.log ((N_tot : ℝ) + 1) ≤ (N_tot : ℝ) / 8 := by
      have hexp : (N_tot : ℝ) + 1 ≤ Real.exp ((N_tot : ℝ) / 8) := by
        have hsq := Real.sum_le_exp_of_nonneg (show 0 ≤ (N_tot : ℝ) / 8 by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two,
          Nat.cast_ofNat] at hsq
        have h256 : (128 : ℝ) ≤ (N_tot : ℝ) := by
          have : 128 ≤ N_tot := by omega
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonneg_right h256 hN_pos.le
        linarith only [hsq, hmul, hN_pos]
      calc Real.log ((N_tot : ℝ) + 1) ≤ Real.log (Real.exp ((N_tot : ℝ) / 8)) :=
            Real.log_le_log (by linarith) hexp
        _ = (N_tot : ℝ) / 8 := Real.log_exp _
    have hlog_PN : Real.log P_N ≤ (Real.log C_poly + (deg_poly : ℝ)) * ((N_tot : ℝ) / 8) := by
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow]
      have hlog1 : 1 ≤ Real.log ((N_tot : ℝ) + 1) := by
        have h4 : Real.exp 1 ≤ (N_tot : ℝ) + 1 := by
          have h256 : (256 : ℝ) ≤ (N_tot : ℝ) := by
            have : 256 ≤ N_tot := by omega
            exact_mod_cast this
          have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2 : ℝ)) := by
            have := Real.add_one_le_exp (-(1 / 2 : ℝ)); linarith
          have h2 : Real.exp (1 / 2 : ℝ) ≤ 2 := by
            rw [Real.exp_neg] at h1
            have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 2 : ℝ)).le
            rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at hmul; linarith only [hmul]
          have h3 : Real.exp 1 = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := by
            rw [← Real.exp_add]; norm_num
          have h4' := mul_le_mul h2 h2 (Real.exp_pos _).le (by norm_num)
          linarith only [h3, h4', h256]
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log ((N_tot : ℝ) + 1) := Real.log_le_log (Real.exp_pos 1) h4
      have hC_nn : 0 ≤ Real.log C_poly := Real.log_nonneg hC_poly1
      have h1 : Real.log C_poly ≤ Real.log C_poly * Real.log ((N_tot : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hlog1 hC_nn; linarith only [this]
      have h2 : (Real.log C_poly + (deg_poly : ℝ)) * Real.log ((N_tot : ℝ) + 1) ≤
          (Real.log C_poly + (deg_poly : ℝ)) * ((N_tot : ℝ) / 8) :=
        mul_le_mul_of_nonneg_left hlog_N1 (by positivity)
      linarith only [h1, h2]
    have hsqrt_le : Real.sqrt (N_tot : ℝ) ≤ (N_tot : ℝ) / 8 := by
      rw [Real.sqrt_le_iff]
      have h256 : (256 : ℝ) ≤ (N_tot : ℝ) := by
        have : 256 ≤ N_tot := by omega
        exact_mod_cast this
      exact ⟨by positivity, by nlinarith⟩
    have hz_ge : 15 * (N_tot : ℝ) / 16 ≤ (totalMass z : ℝ) := by
      have : 15 * N_tot ≤ 16 * totalMass z := by omega
      have : (15 * N_tot : ℝ) ≤ 16 * (totalMass z : ℝ) := by exact_mod_cast this
      linarith
    have hmul_z := mul_le_mul_of_nonneg_right hz_ge (by linarith only [hθlogR_ge, hA_c_pos] : 0 ≤ θ * Real.log R)
    have hmul_A := mul_le_mul_of_nonneg_left hθlogR_ge (show 0 ≤ (N_tot : ℝ) / 16 by positivity)
    have hC_nn : 0 ≤ Real.log C_poly * (N_tot : ℝ) := mul_nonneg (Real.log_nonneg hC_poly1) hN_pos.le
    have hdeg_nn : 0 ≤ (deg_poly : ℝ) * (N_tot : ℝ) := by positivity
    have hCe_nn : 0 ≤ C_exp * (N_tot : ℝ) := mul_nonneg hC_exp_nn hN_pos.le
    linarith only [hmul_z, hmul_A, hlog_PN, hsqrt_le, hC_nn, hdeg_nn, hCe_nn, hN_pos]
  -- Define capped test function `F z = if totalMass z ≤ N_tot then min (RD.D z) H else H`
  let F : (S → ℕ) → ℝ := fun z => if totalMass z ≤ N_tot then min (RD.D z) H else H
  set Ball : Finset (S → ℕ) :=
    (Fintype.piFinset fun _ : S => Finset.range (N_tot + 1)).filter (fun z => totalMass z ≤ N_tot)
  have hmem_Ball : ∀ z : S → ℕ, z ∈ Ball ↔ totalMass z ≤ N_tot := by
    intro z
    simp only [Ball, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
    intro hle q
    have hq : z q ≤ totalMass z :=
      Finset.single_le_sum (f := fun s => z s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  set U : Finset (S → ℕ) := Ball.filter (fun z => RD.D z < H)
  have hmem_U : ∀ z : S → ℕ, z ∈ U ↔ totalMass z ≤ N_tot ∧ RD.D z < H := fun z => by
    simp only [U, Finset.mem_filter, hmem_Ball]
  have hstepF : ∀ z : S → ℕ, N.observableGenerator κV F z ≤
      if z ∈ U then RD.lam_sw * H else 0 := by
    intro z
    by_cases hzU : z ∈ U
    · rw [ite_eq_left_iff.mpr fun h => absurd hzU h]
      obtain ⟨hzN, hzH⟩ := (hmem_U z).mp hzU
      have hFz : F z = RD.D z := by dsimp only [F]; simp [hzN, min_eq_left hzH.le]
      have hrow := RD.hrow z hzN (fun _ => 1) (fun _ => ⟨by linarith, by linarith⟩)
      have hrow' : N.observableGenerator κV RD.D z ≤ RD.lam_sw * (RD.D z - RD.E z) := by
        unfold observableGenerator
        have h1 : (∑ r : N.R, (1 : ℝ) * N.stochasticMassActionRate κV z r * (RD.D (N.fireCount z r) - RD.D z)) =
            ∑ r : N.R, N.stochasticMassActionRate κV z r * (RD.D (N.fireCount z r) - RD.D z) := by
          simp only [one_mul]
        rw [h1] at hrow
        linarith
      have hLF_le : N.observableGenerator κV F z ≤ N.observableGenerator κV RD.D z := by
        unfold observableGenerator
        refine Finset.sum_le_sum fun r _ => ?_
        by_cases hen : N.Enabled z r
        · refine mul_le_mul_of_nonneg_left ?_ (N.stochasticMassActionRate_nonneg κV z r)
          rw [hFz]
          have hnext : F (N.fireCount z r) ≤ RD.D (N.fireCount z r) := by
            dsimp only [F]
            by_cases hm : totalMass (N.fireCount z r) ≤ N_tot
            · rw [ite_eq_left_iff.mpr fun h => absurd hm h]; exact min_le_left _ _
            · rw [ite_eq_right_iff.mpr fun h => absurd h hm]
              have hcol_z : N_tot - q_mol ≤ totalMass z := by
                have := (hq_mol_mass z r hen).1; omega
              exact absurd (hcollar z hcol_z hzN) (not_le.mpr hzH)
          linarith
        · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul, zero_mul]
      have hDE : RD.lam_sw * (RD.D z - RD.E z) ≤ RD.lam_sw * H :=
        mul_le_mul_of_nonneg_left (by linarith [RD.hE_pos z]) RD.hlam_pos.le
      linarith
    · rw [ite_eq_right_iff.mpr fun h => absurd h hzU]
      have hFz : F z = H := by
        dsimp only [F]
        by_cases hzN : totalMass z ≤ N_tot
        · have hge : H ≤ RD.D z := by by_contra hlt'; exact hzU ((hmem_U z).mpr ⟨hzN, not_le.mp hlt'⟩)
          simp [hzN, min_eq_right hge]
        · simp [hzN]
      unfold observableGenerator
      refine Finset.sum_nonpos fun r _ => ?_
      have hleH : F (N.fireCount z r) ≤ H := by
        dsimp only [F]; split_ifs; exact min_le_right _ _; exact le_rfl
      exact mul_nonpos_of_nonneg_of_nonpos (N.stochasticMassActionRate_nonneg κV z r) (by linarith)
  have hfin_F : {z : S → ℕ | F z ≠ H}.Finite :=
    Ball.finite_toSet.subset fun z hz => by
      by_contra hnot
      have hgt : ¬ totalMass z ≤ N_tot := fun h => hnot ((hmem_Ball z).mpr h)
      exact hz (by dsimp only [F]; simp [hgt])
  have havg_L := tsum_mul_observableGenerator_discounted_const N κV hb F H hfin_F
  have hsum_L : Summable (fun z => p z * N.observableGenerator κV F z) := by
    set S_supp : Finset (S → ℕ) :=
      U ∪ Finset.univ.biUnion (fun r : N.R => U.image (fun y => N.predCount y r))
    refine summable_of_ne_finset_zero (s := S_supp) fun z hnot => ?_
    have hnotU : z ∉ U := fun h => hnot (Finset.mem_union_left _ h)
    have hFz : F z = H := by
      dsimp only [F]
      by_cases hzN : totalMass z ≤ N_tot
      · have hge : H ≤ RD.D z := by by_contra hlt'; exact hnotU ((hmem_U z).mpr ⟨hzN, not_le.mp hlt'⟩)
        simp [hzN, min_eq_right hge]
      · simp [hzN]
    have hL0 : N.observableGenerator κV F z = 0 := by
      unfold observableGenerator
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hen : N.Enabled z r
      · have hnextU : N.fireCount z r ∉ U := by
          intro hmem
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
          exact Finset.mem_image.mpr ⟨N.fireCount z r, hmem, N.predCount_fireCount hen⟩
        have hFnext : F (N.fireCount z r) = H := by
          dsimp only [F]
          by_cases hm : totalMass (N.fireCount z r) ≤ N_tot
          · have hge : H ≤ RD.D (N.fireCount z r) := by
              by_contra hlt'; exact hnextU ((hmem_U _).mpr ⟨hm, not_le.mp hlt'⟩)
            simp [hm, min_eq_right hge]
          · simp [hm]
        rw [hFz, hFnext, sub_self, mul_zero]
      · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV z r hen, zero_mul]
    rw [hL0, mul_zero]
  have hsum_rhs : Summable (fun z => p z * (if z ∈ U then RD.lam_sw * H else 0)) :=
    summable_of_ne_finset_zero (s := U) fun z hz => by
      rw [ite_eq_right_iff.mpr fun h => absurd h hz, mul_zero]
  have hL_le_lamH : ∑' z, p z * N.observableGenerator κV F z ≤ RD.lam_sw * H := by
    calc ∑' z, p z * N.observableGenerator κV F z
        ≤ ∑' z, p z * (if z ∈ U then RD.lam_sw * H else 0) :=
          hsum_L.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left (hstepF z) (hb.1 z)) hsum_rhs
      _ ≤ ∑' z, p z * (RD.lam_sw * H) :=
          hsum_rhs.tsum_le_tsum (fun z => mul_le_mul_of_nonneg_left
            (by split_ifs; exact le_rfl; exact mul_nonneg RD.hlam_pos.le hH_pos.le) (hb.1 z))
            (hp_sum.mul_right _)
      _ = (∑' z, p z) * (RD.lam_sw * H) := tsum_mul_right
      _ ≤ 1 * (RD.lam_sw * H) := mul_le_mul_of_nonneg_right hp_le1 (mul_nonneg RD.hlam_pos.le hH_pos.le)
      _ = RD.lam_sw * H := one_mul _
  -- Lower bound on `∑' z, p z * (F z - H) - (F o₀ - H)` using `0 ≤ F z`:
  have hF_nn : ∀ z, 0 ≤ F z := fun z => by
    dsimp only [F]; split_ifs; exact le_min (RD.hD_pos z).le hH_pos.le; exact hH_pos.le
  have havg_lower : H * δ - F o₀ ≤ (∑' z, p z * (F z - H)) - (F o₀ - H) := by
    have hsum_pF : Summable (fun z => p z * F z) :=
      Summable.of_nonneg_of_le (fun z => mul_nonneg (hb.1 z) (hF_nn z))
        (fun z => mul_le_mul_of_nonneg_left (by dsimp only [F]; split_ifs; exact min_le_right _ _; exact le_rfl) (hb.1 z))
        (hp_sum.mul_right H)
    have hsplit : (∑' z, p z * (F z - H)) = (∑' z, p z * F z) - H * (∑' z, p z) := by
      have : (fun z => p z * (F z - H)) = fun z => p z * F z - p z * H := by ext z; ring
      rw [this, hsum_pF.tsum_sub (hp_sum.mul_right H), tsum_mul_right, mul_comm]
    have hpF_nn : 0 ≤ ∑' z, p z * F z := tsum_nonneg fun z => mul_nonneg (hb.1 z) (hF_nn z)
    rw [hsplit]
    dsimp only [δ]
    linarith
  -- Combine: `α * (H * δ - F o₀) ≤ RD.lam_sw * H`, divide by `α * H`: `δ ≤ F o₀ / H + RD.lam_sw / α`
  have hδ_le : δ ≤ F o₀ / H + RD.lam_sw / α := by
    have h1 : α * (H * δ - F o₀) ≤ RD.lam_sw * H := by
      calc α * (H * δ - F o₀)
          ≤ α * ((∑' z, p z * (F z - H)) - (F o₀ - H)) := mul_le_mul_of_nonneg_left havg_lower hα_pos.le
        _ = ∑' z, p z * N.observableGenerator κV F z := havg_L.symm
        _ ≤ RD.lam_sw * H := hL_le_lamH
    have h2 : δ - F o₀ / H ≤ RD.lam_sw / α := by
      rw [le_div_iff₀ hα_pos]
      have h3 : (δ - F o₀ / H) * α * H ≤ RD.lam_sw * H := by
        have heq : (δ - F o₀ / H) * α * H = α * (H * δ - F o₀) := by
          field_simp [hH_pos.ne']
        linarith
      exact le_of_mul_le_mul_right h3 hH_pos
    linarith
  -- Both terms on the RHS are `< δ / 2`!
  have hterm1 : F o₀ / H < δ / 2 := by
    have hFo_le : F o₀ ≤ P_N * (C_base * t) ^ (totalMass o₀) := by
      have ho_le : totalMass o₀ ≤ N_tot := by omega
      have h1 : F o₀ ≤ RD.D o₀ := by dsimp only [F]; simp [ho_le]
      have h2 := (RD.hD_hi o₀ ho_le).trans (mul_le_mul_of_nonneg_left (RD.hE_hi o₀ ho_le) hPN_pos.le)
      exact h1.trans h2
    have hdiv_le : F o₀ / H ≤ P_N * C_base ^ (totalMass o₀) * Real.exp (-(N_tot : ℝ) / 4) := by
      rw [div_le_iff₀ hH_pos]
      calc F o₀ ≤ P_N * (C_base * t) ^ (totalMass o₀) := hFo_le
        _ = P_N * C_base ^ (totalMass o₀) * t ^ (totalMass o₀) := by rw [mul_pow]; ring
        _ ≤ P_N * C_base ^ (totalMass o₀) * (Real.exp (-(N_tot : ℝ) / 4) * H) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            -- `t^(totalMass o₀) ≤ exp(-N_tot/4) * t^(7*N_tot/8)` since `t ≥ exp 1` and `totalMass o₀ + N_tot/4 ≤ 7*N_tot/8`!
            have hpow_le : t ^ (totalMass o₀) * Real.exp ((N_tot : ℝ) / 4) ≤ H := by
              have h1 : t ^ (totalMass o₀) = t ^ ((totalMass o₀ : ℝ)) := (Real.rpow_natCast t _).symm
              have h2 : Real.exp ((N_tot : ℝ) / 4) ≤ t ^ ((N_tot : ℝ) / 4) := by
                have := Real.rpow_le_rpow (Real.exp_pos 1).le ht_ge_e (show 0 ≤ (N_tot : ℝ) / 4 by positivity)
                rwa [← Real.exp_mul, one_mul] at this
              calc t ^ (totalMass o₀) * Real.exp ((N_tot : ℝ) / 4)
                  ≤ t ^ ((totalMass o₀ : ℝ)) * t ^ ((N_tot : ℝ) / 4) := by
                    rw [h1]; exact mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg ht_pos.le _)
                _ = t ^ ((totalMass o₀ : ℝ) + (N_tot : ℝ) / 4) := (Real.rpow_add ht_pos _ _).symm
                _ ≤ t ^ (7 * (N_tot : ℝ) / 8) := by
                    refine Real.rpow_le_rpow_of_exponent_le (by linarith only [ht_ge2]) ?_
                    have : 8 * (totalMass o₀ : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast (by omega : 8 * totalMass o₀ ≤ N_tot)
                    linarith
            have hmul := mul_le_mul_of_nonneg_left hpow_le (Real.exp_pos (-(N_tot : ℝ) / 4)).le
            have hcancel : Real.exp (-(N_tot : ℝ) / 4) * (t ^ (totalMass o₀) * Real.exp ((N_tot : ℝ) / 4)) =
                t ^ (totalMass o₀) := by
              rw [mul_left_comm, ← Real.exp_add, show -(N_tot : ℝ) / 4 + (N_tot : ℝ) / 4 = 0 by ring,
                Real.exp_zero, mul_one]
            linarith
        _ = P_N * C_base ^ (totalMass o₀) * Real.exp (-(N_tot : ℝ) / 4) * H := by ring
    exact lt_of_le_of_lt hdiv_le (hN₂ N_tot hN_ge_N2)
  have hterm2 : RD.lam_sw / α < δ / 2 := by
    have h1 : RD.lam_sw / α ≤ (P_N * V) / (α * w) := by
      rw [div_le_iff₀ hα_pos]
      have h2 := RD.hlam_hi
      have heq : P_N * V / (α * w) * α = P_N * V / w := by
        rw [mul_comm α w, ← div_div, div_mul_cancel₀ _ hα_pos.ne']
      linarith
    exact lt_of_le_of_lt h1 (hN₁ N_tot hN_ge_N1)
  linarith

/-! ### Part 4: Limit `α ↓ 0`, existence, non-explosion, uniqueness, and `Target N κ` -/

/-- Under `ResetRowsHypothesis N κ`, for any weakly reversible network `N` (nonempty species) and
any positive concentration anchor `o V / V → xstar`, there exist `M_hi', V_hi' ≥ 1` such that for
every `V ≥ V_hi'`:
1. There exists a unique `p` satisfying `InvariantOn N (N.volumeScale κ V hV) (o V) p`;
2. That `p` is `IsCMEStationary`;
3. That `p` satisfies the exponential upper tail bound `∑' n, (if M * V < totalMass n then p n else 0) ≤ exp(-(M/4)*V)` for all `M ≥ M_hi'`. -/
theorem exists_unique_stationary_of_resetRows
    (N : Network S) [Nonempty S] (hWR : N.WeaklyReversible)
    (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q : S, Tendsto (fun V => (o V q : ℝ) / V) atTop (𝓝 (xstar q)))
    (hRR : ResetRowsHypothesis N κ) :
    ∃ M_hi' V_hi' : ℝ, 1 ≤ M_hi' ∧ 1 ≤ V_hi' ∧
      ∀ (V : ℝ) (hV : 0 < V), V_hi' ≤ V →
        ∃ p : (S → ℕ) → ℝ,
          InvariantOn N (N.volumeScale κ V hV) (o V) p ∧
          N.IsCMEStationary (N.volumeScale κ V hV) p ∧
          (∀ μ, InvariantOn N (N.volumeScale κ V hV) (o V) μ → μ = p) ∧
          (∀ M : ℝ, M_hi' ≤ M →
            ∑' n : S → ℕ, (if M * V < (totalMass n : ℝ) then p n else 0) ≤
              Real.exp (-(M / 4) * V)) := by
  obtain ⟨M_hi, V_hi, hM_hi1, hV_hi1, hlevel⟩ :=
    level_bound_of_resetRows N hWR κ hRR o xstar hxstar ho
  obtain ⟨M_hi', V_hi', hM_hi'1, hV_hi'1, htail⟩ :=
    upper_tail_of_resetRows N hWR κ o xstar hxstar ho hRR
  refine ⟨max M_hi M_hi', max V_hi V_hi', le_trans hM_hi1 (le_max_left _ _),
    le_trans hV_hi1 (le_max_left _ _), fun V hV hV_ge => ?_⟩
  have hV_ge_hi : V_hi ≤ V := le_trans (le_max_left _ _) hV_ge
  have hV_ge_hi' : V_hi' ≤ V := le_trans (le_max_right _ _) hV_ge
  have hV1 : 1 ≤ V := le_trans hV_hi1 hV_ge_hi
  set κV := N.volumeScale κ V hV
  set o₀ := o V
  -- 1. Build normalized discounted-balanced laws `p_k` at `α_k = 1 / (k + 1)`
  have hα_law : ∀ k : ℕ, ∃ pk : (S → ℕ) → ℝ,
      HasSum pk 1 ∧
      (∀ n, ¬ (N.jumpSystem κV).ReachPos o₀ n → pk n = 0) ∧
      IsDiscountedBalanced N κV o₀ (1 / ((k : ℝ) + 1)) pk := by
    intro k
    have hα_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨pk, hpk_sum, hpk_le1, hpk_supp, hpk_bal⟩ :=
      exists_discounted_balanced_subprob N κV o₀ hα_pos
    have hpk_one : HasSum pk 1 :=
      hasSum_one_of_discounted_resetRows N κ hRR hV hV1 o₀ hα_pos hpk_sum hpk_le1 hpk_bal
    exact ⟨pk, hpk_one, hpk_supp, hpk_bal⟩
  choose p_seq hp_one hp_supp hp_bal using hα_law
  have hp_le1 : ∀ k n, p_seq k n ≤ 1 := fun k n => by
    have := (hp_one k).summable.le_tsum n fun z _ => (hp_bal k).1 z
    rwa [(hp_one k).tsum_eq] at this
  -- 2. Extract pointwise subsequential limit `p` along `φ : ℕ → ℕ`
  obtain ⟨p, φ, hφ_mono, hp_nn, _, hp_lim⟩ :=
    exists_pointwise_subseq p_seq (fun k n => (hp_bal k).1 n) hp_le1
  have hp_supp_lim : ∀ n, ¬ (N.jumpSystem κV).ReachPos o₀ n → p n = 0 := fun n hnr =>
    tendsto_nhds_unique (hp_lim n) (by simp only [hp_supp _ n hnr]; exact tendsto_const_nhds)
  -- 3. `p` satisfies `IsCMEStationary κV p`
  have hp_cme : N.IsCMEStationary κV p := by
    refine ((isDiscountedBalanced_zero_iff N κV o₀ p).mp ⟨hp_nn, fun m => ?_⟩).2
    have hα_lim : Tendsto (fun j : ℕ => (1 : ℝ) / (((φ j : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      exact h1.comp hφ_mono.tendsto_atTop
    have hlhs : Tendsto (fun j => (∑ r : N.R, N.cmeInflow κV (p_seq (φ j)) m r) +
          (if m = o₀ then (1 : ℝ) / (((φ j : ℕ) : ℝ) + 1) else 0))
        atTop (𝓝 ((∑ r : N.R, N.cmeInflow κV p m r) + (if m = o₀ then (0 : ℝ) else 0))) := by
      refine (tendsto_finsetSum Finset.univ fun r _ => ?_).add ?_
      · unfold cmeInflow
        by_cases hprec : ∀ q, (N.reaction r).target q ≤ m q
        · simp only [ite_eq_left_iff.mpr (fun h => absurd hprec h)]; exact (hp_lim _).mul_const _
        · simp only [ite_eq_right_iff.mpr (fun h => absurd h hprec)]; exact tendsto_const_nhds
      · by_cases hm : m = o₀
        · simp only [hm, ↓reduceIte]; exact hα_lim
        · simp only [hm, ↓reduceIte]; exact tendsto_const_nhds
    have hrhs : Tendsto (fun j => p_seq (φ j) m * (N.exitRate κV m + 1 / (((φ j : ℕ) : ℝ) + 1)))
        atTop (𝓝 (p m * (N.exitRate κV m + 0))) :=
      (hp_lim m).mul (tendsto_const_nhds.add hα_lim)
    exact tendsto_nhds_unique (hlhs.congr fun j => (hp_bal (φ j)).2 m) hrhs
  -- 4. Tightness from `upper_tail_of_resetRows` proves `HasSum p 1`
  have hp_fin : ∀ F : Finset (S → ℕ), ∑ n ∈ F, p n ≤ 1 := by
    intro F
    have hlim := tendsto_finsetSum F fun n _ => hp_lim n
    refine le_of_tendsto' hlim fun j => ?_
    have hle := (hp_one (φ j)).summable.sum_le_tsum F fun z _ => (hp_bal (φ j)).1 z
    rwa [(hp_one (φ j)).tsum_eq] at hle
  have hp_sum : Summable p := summable_of_sum_le hp_nn hp_fin
  have hp_one_lim : HasSum p 1 := by
    suffices hge1 : 1 ≤ ∑' n, p n by
      have heq : ∑' n, p n = 1 := le_antisymm (hp_sum.tsum_le_of_sum_le hp_fin) hge1
      rw [← heq]; exact hp_sum.hasSum
    by_contra hlt; push Not at hlt
    set ε : ℝ := (1 - ∑' n, p n) / 2
    have hε_pos : 0 < ε := by dsimp only [ε]; linarith
    -- Pick `M ≥ M_hi'` so `exp(-(M/4)*V) < ε`
    set M : ℝ := max M_hi' (4 * (Real.log (1 / ε) + 1))
    have hM_ge : M_hi' ≤ M := le_max_left _ _
    have hexp_lt : Real.exp (-(M / 4) * V) < ε := by
      have h1 : Real.log (1 / ε) + 1 ≤ M / 4 := by
        have := le_max_right M_hi' (4 * (Real.log (1 / ε) + 1)); linarith
      have h2 : Real.log (1 / ε) < (M / 4) * V := by
        have hpos : 0 < M / 4 := by linarith [le_trans hM_hi'1 hM_ge]
        have := mul_le_mul_of_nonneg_left hV1 hpos.le
        linarith
      rw [Real.log_div one_ne_zero hε_pos.ne', Real.log_one, zero_sub] at h2
      calc Real.exp (-(M / 4) * V) < Real.exp (Real.log ε) := Real.exp_lt_exp.mpr (by linarith)
        _ = ε := Real.exp_log hε_pos
    set K_M : ℕ := ⌊M * V⌋₊
    set B_M : Finset (S → ℕ) :=
      (Fintype.piFinset fun _ : S => Finset.range (K_M + 1)).filter (fun n => totalMass n ≤ K_M)
    have hmem_BM : ∀ n : S → ℕ, n ∈ B_M ↔ (totalMass n : ℝ) ≤ M * V := by
      intro n
      have hMV_nn : 0 ≤ M * V := by positivity
      simp only [B_M, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
      constructor
      · intro ⟨_, hle⟩; exact le_trans (by exact_mod_cast hle) (Nat.floor_le hMV_nn)
      · intro hle
        have hnat : totalMass n ≤ K_M := Nat.le_floor hle
        refine ⟨fun q => ?_, hnat⟩
        have hq : n q ≤ totalMass n :=
          Finset.single_le_sum (f := fun s => n s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
        omega
    have hBM_ge : ∀ j : ℕ, 1 - ε ≤ ∑ n ∈ B_M, p_seq (φ j) n := by
      intro j
      have hα_pos : (0 : ℝ) ≤ 1 / (((φ j : ℕ) : ℝ) + 1) := by positivity
      have hα_le1 : (1 : ℝ) / (((φ j : ℕ) : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ j)]) (by positivity)
      have htail_j := htail V hV hV_ge_hi' M hM_ge (1 / (((φ j : ℕ) : ℝ) + 1)) hα_pos hα_le1
        (p_seq (φ j)) (hp_one (φ j)) (hp_supp (φ j)) (hp_bal (φ j))
      have hsplit : (∑ n ∈ B_M, p_seq (φ j) n) +
          (∑' n : S → ℕ, if M * V < (totalMass n : ℝ) then p_seq (φ j) n else 0) = 1 := by
        have hsum_in : Summable (fun n : S → ℕ => if (totalMass n : ℝ) ≤ M * V then p_seq (φ j) n else 0) :=
          summable_of_ne_finset_zero (s := B_M) fun n hn => by
            rw [ite_eq_right_iff]; intro h; exact absurd ((hmem_BM n).mpr h) hn
        have hsum_out : Summable (fun n : S → ℕ => if M * V < (totalMass n : ℝ) then p_seq (φ j) n else 0) :=
          Summable.of_nonneg_of_le (fun n => by split_ifs; exact (hp_bal (φ j)).1 n; exact le_rfl)
            (fun n => by split_ifs; exact le_rfl; exact (hp_bal (φ j)).1 n) (hp_one (φ j)).summable
        have hBM_eq : (∑ n ∈ B_M, p_seq (φ j) n) =
            ∑' n : S → ℕ, if (totalMass n : ℝ) ≤ M * V then p_seq (φ j) n else 0 := by
          rw [tsum_eq_sum (s := B_M) fun n hn => by
            rw [ite_eq_right_iff]; intro h; exact absurd ((hmem_BM n).mpr h) hn]
          exact Finset.sum_congr rfl fun n hn => by
            symm; rw [ite_eq_left_iff]; intro h; exact absurd ((hmem_BM n).mp hn) h
        rw [hBM_eq, ← hsum_in.tsum_add hsum_out]
        have hadd : (fun n : S → ℕ => (if (totalMass n : ℝ) ≤ M * V then p_seq (φ j) n else 0) +
            (if M * V < (totalMass n : ℝ) then p_seq (φ j) n else 0)) = p_seq (φ j) := by
          ext n; by_cases h : (totalMass n : ℝ) ≤ M * V
          · simp [h, not_lt.mpr h]
          · simp [h, lt_of_not_ge h]
        rw [hadd, (hp_one (φ j)).tsum_eq]
      linarith
    have hlim_BM : 1 - ε ≤ ∑ n ∈ B_M, p n :=
      ge_of_tendsto' (tendsto_finsetSum B_M fun n _ => hp_lim n) hBM_ge
    have hle_tsum : ∑ n ∈ B_M, p n ≤ ∑' n, p n := hp_sum.sum_le_tsum B_M fun n _ => hp_nn n
    dsimp only [ε] at hlim_BM
    linarith
  -- 5. `p` inherits the level bound → `Summable (p * exitRate)` → `InvariantOn N κV o₀ p`
  have hp_level : ∀ n, M_hi * V ≤ (totalMass n : ℝ) → p n ≤ Real.exp (-(totalMass n : ℝ)) := by
    intro n hn
    exact le_of_tendsto' (hp_lim n) fun j =>
      hlevel V hV hV_ge_hi (1 / (((φ j : ℕ) : ℝ) + 1)) (by positivity)
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (φ j)]) (by positivity))
        (p_seq (φ j)) (hp_one (φ j)) (hp_supp (φ j)) (hp_bal (φ j)) n hn
  have hexit_sum : Summable (fun n => p n * N.exitRate κV n) :=
    summable_exitRate_of_level_bound N κV p hp_nn hp_level
  have hrate_sum : ∀ r : N.R, Summable (fun n => p n * N.stochasticMassActionRate κV n r) := fun r =>
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (hp_nn n) (N.stochasticMassActionRate_nonneg κV n r))
      (fun n => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun r' => N.stochasticMassActionRate κV n r')
          (fun r' _ => N.stochasticMassActionRate_nonneg κV n r') (Finset.mem_univ r)) (hp_nn n))
      hexit_sum
  have hp_inv : InvariantOn N κV o₀ p :=
    ⟨hp_nn, hp_one_lim, hp_supp_lim,
      fun t ht m => tsum_mul_transition_of_cmeStationary N κV hp_cme hp_nn hp_sum hrate_sum ht m⟩
  -- 6. Positivity on `E = {n | ReachPos o₀ n}`, non-explosion on `E`, and uniqueness via `invariant_unique`
  set E : Set (S → ℕ) := {n | (N.jumpSystem κV).ReachPos o₀ n}
  have hE_closed : ∀ a ∈ E, ∀ r : N.R, 0 < (N.jumpSystem κV).rate r a → (N.jumpSystem κV).next r a ∈ E :=
    fun a ha r hr => Relation.ReflTransGen.tail ha ⟨r, hr, rfl⟩
  have hE_irr : ∀ a ∈ E, ∀ b ∈ E, (N.jumpSystem κV).ReachPos a b := fun a ha b hb =>
    (reachPos_symm N κV hWR ha).trans hb
  have hp_pos_E : ∀ a ∈ E, 0 < p a := by
    have hex_pos : ∃ n₀, 0 < p n₀ := by
      by_contra hall; push Not at hall
      have hp0 : ∀ n, p n = 0 := fun n => le_antisymm (hall n) (hp_nn n)
      have htsum0 : ∑' n, p n = 0 := by simp [hp0]
      linarith [hp_one_lim.tsum_eq]
    obtain ⟨n₀, hn₀_pos⟩ := hex_pos
    have hn₀_E : n₀ ∈ E := by
      by_contra hnot; exact hn₀_pos.ne' (hp_supp_lim n₀ hnot)
    have hstep_pos : ∀ {u v : S → ℕ}, 0 < p u →
        (∃ r : N.R, 0 < (N.jumpSystem κV).rate r u ∧ v = (N.jumpSystem κV).next r u) → 0 < p v := by
      intro u v hpu ⟨r, hr_pos, hv_eq⟩
      have hbal0 : IsDiscountedBalanced N κV o₀ 0 p :=
        (isDiscountedBalanced_zero_iff N κV o₀ p).mpr ⟨hp_nn, hp_cme⟩
      have hen : N.Enabled u r := by
        by_contra hdis
        exact hr_pos.ne' (N.stochasticMassActionRate_eq_zero_of_not_enabled κV u r hdis)
      have hfire_eq : N.fireCount u r = v := by
        rw [hv_eq, N.fireCount_of_enabled hen]; rfl
      have hedge := edge_flow_le_discounted N κV le_rfl hbal0 hen
      rw [add_zero, hfire_eq] at hedge
      have hprod_pos : 0 < p u * N.stochasticMassActionRate κV u r := mul_pos hpu hr_pos
      by_contra hle; push Not at hle
      have hpv0 : p v = 0 := le_antisymm hle (hp_nn v)
      rw [hpv0, zero_mul] at hedge
      linarith
    intro a ha
    have hreach : (N.jumpSystem κV).ReachPos n₀ a := hE_irr n₀ hn₀_E a ha
    clear ha
    induction hreach with
    | refl => exact hn₀_pos
    | @tail c d _ hcd ih => exact hstep_pos ih hcd
  have hE_stoch : ∀ t : ℝ, 0 ≤ t → ∀ a ∈ E, HasSum (fun b => (N.jumpSystem κV).Pmin t a b) 1 := by
    intro t ht
    have hP_sum : ∀ a, Summable (fun b => (N.jumpSystem κV).Pmin t a b) := fun a =>
      summable_of_sum_le (fun b => (N.jumpSystem κV).Pmin_nonneg t ht a b)
        (fun F => (N.jumpSystem κV).sum_Pmin_le_one t ht a F)
    have hP_le1 : ∀ a, ∑' b, (N.jumpSystem κV).Pmin t a b ≤ 1 := fun a =>
      (hP_sum a).tsum_le_of_sum_le fun F => (N.jumpSystem κV).sum_Pmin_le_one t ht a F
    -- Double-sum identity via `ENNReal.tsum_comm`: `∑' a, p a * (∑' b, Pmin t a b) = 1`
    have hdouble : ∑' a, p a * (∑' b, (N.jumpSystem κV).Pmin t a b) = 1 := by
      have henn_eq : (∑' a, ENNReal.ofReal (p a * ∑' b, (N.jumpSystem κV).Pmin t a b)) =
          ENNReal.ofReal 1 := by
        calc ∑' a, ENNReal.ofReal (p a * ∑' b, (N.jumpSystem κV).Pmin t a b)
            = ∑' a, ∑' b, ENNReal.ofReal (p a * (N.jumpSystem κV).Pmin t a b) := by
              refine tsum_congr fun a => ?_
              rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
                (fun b => mul_nonneg (hp_nn a) ((N.jumpSystem κV).Pmin_nonneg t ht a b))
                ((hP_sum a).mul_left (p a))]
          _ = ∑' b, ∑' a, ENNReal.ofReal (p a * (N.jumpSystem κV).Pmin t a b) := tsum_comm
          _ = ∑' b, ENNReal.ofReal (p b) := by
              refine tsum_congr fun b => ?_
              have hsum_b : Summable (fun a => p a * (N.jumpSystem κV).Pmin t a b) :=
                Summable.of_nonneg_of_le
                  (fun a => mul_nonneg (hp_nn a) ((N.jumpSystem κV).Pmin_nonneg t ht a b))
                  (fun a => mul_le_of_le_one_right (hp_nn a) ((N.jumpSystem κV).Pmin_le_one t ht a b))
                  hp_sum
              have hinv_b : ∑' a, p a * (N.jumpSystem κV).Pmin t a b = p b := hp_inv.2.2.2 t ht b
              rw [← ENNReal.ofReal_tsum_of_nonneg
                (fun a => mul_nonneg (hp_nn a) ((N.jumpSystem κV).Pmin_nonneg t ht a b)) hsum_b,
                hinv_b]
          _ = ENNReal.ofReal 1 := by
              rw [← ENNReal.ofReal_tsum_of_nonneg hp_nn hp_sum, hp_one_lim.tsum_eq]
      have hsum_lhs : Summable (fun a => p a * ∑' b, (N.jumpSystem κV).Pmin t a b) :=
        Summable.of_nonneg_of_le
          (fun a => mul_nonneg (hp_nn a) (tsum_nonneg fun b => (N.jumpSystem κV).Pmin_nonneg t ht a b))
          (fun a => mul_le_of_le_one_right (hp_nn a) (hP_le1 a)) hp_sum
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun a => mul_nonneg (hp_nn a) (tsum_nonneg fun b => (N.jumpSystem κV).Pmin_nonneg t ht a b))
        hsum_lhs] at henn_eq
      exact (ENNReal.ofReal_eq_ofReal_iff
        (tsum_nonneg fun a => mul_nonneg (hp_nn a) (tsum_nonneg fun b => (N.jumpSystem κV).Pmin_nonneg t ht a b))
        zero_le_one).mp henn_eq
    have hdiff_zero : ∑' a, p a * (1 - ∑' b, (N.jumpSystem κV).Pmin t a b) = 0 := by
      have hsum_lhs : Summable (fun a => p a * ∑' b, (N.jumpSystem κV).Pmin t a b) :=
        Summable.of_nonneg_of_le
          (fun a => mul_nonneg (hp_nn a) (tsum_nonneg fun b => (N.jumpSystem κV).Pmin_nonneg t ht a b))
          (fun a => mul_le_of_le_one_right (hp_nn a) (hP_le1 a)) hp_sum
      have hfun : (fun a => p a * (1 - ∑' b, (N.jumpSystem κV).Pmin t a b)) =
          fun a => p a - p a * ∑' b, (N.jumpSystem κV).Pmin t a b := by ext a; ring
      rw [hfun, hp_sum.tsum_sub hsum_lhs, hp_one_lim.tsum_eq, hdouble, sub_self]
    intro a ha
    have hterm_nn : ∀ c, 0 ≤ p c * (1 - ∑' b, (N.jumpSystem κV).Pmin t c b) := fun c =>
      mul_nonneg (hp_nn c) (sub_nonneg.mpr (hP_le1 c))
    have hsum_diff : Summable (fun c => p c * (1 - ∑' b, (N.jumpSystem κV).Pmin t c b)) :=
      Summable.of_nonneg_of_le hterm_nn
        (fun c => mul_le_of_le_one_right (hp_nn c)
          (sub_le_self 1 (tsum_nonneg fun b => (N.jumpSystem κV).Pmin_nonneg t ht c b))) hp_sum
    have hle0 : p a * (1 - ∑' b, (N.jumpSystem κV).Pmin t a b) ≤ 0 := by
      calc p a * (1 - ∑' b, (N.jumpSystem κV).Pmin t a b)
          ≤ ∑' c, p c * (1 - ∑' b, (N.jumpSystem κV).Pmin t c b) := hsum_diff.le_tsum a fun c _ => hterm_nn c
        _ = 0 := hdiff_zero
    have h1eq : ∑' b, (N.jumpSystem κV).Pmin t a b = 1 := by
      have hge0 := hterm_nn a
      have hprod0 : p a * (1 - ∑' b, (N.jumpSystem κV).Pmin t a b) = 0 := le_antisymm hle0 hge0
      rcases mul_eq_zero.mp hprod0 with hpa0 | hsub0
      · exact absurd hpa0 (hp_pos_E a ha).ne'
      · linarith
    rw [← h1eq]; exact (hP_sum a).hasSum
  have hp_uniq : ∀ μ, InvariantOn N κV o₀ μ → μ = p := by
    intro μ hμ
    ext b
    exact (N.jumpSystem κV).invariant_unique hE_closed hE_irr hE_stoch
      hp_nn hp_supp_lim hp_one_lim hp_inv.2.2.2
      hμ.1 hμ.2.2.1 hμ.2.1 hμ.2.2.2 b
  refine ⟨p, hp_inv, hp_cme, hp_uniq, fun M hM => ?_⟩
  exact htail V hV hV_ge_hi' M (le_trans (le_max_right _ _) hM) 0 le_rfl zero_le_one p
    hp_one_lim hp_supp_lim ((isDiscountedBalanced_zero_iff N κV o₀ p).mpr ⟨hp_nn, hp_cme⟩)

/-- **General large-volume exponential stationary permanence (conditional on `ResetRowsHypothesis`)**:
for any finite weakly reversible mass-action network `N` with positive rate constants `κ`,
if `ResetRowsHypothesis N κ` holds, then `Target N κ` holds! -/
theorem general_stationary_permanence_of_resetRows
    (N : Network S) (hWR : N.WeaklyReversible) (κ : N.RateConstants)
    (hRR : ResetRowsHypothesis N κ) :
    Target N κ := by
  intro o xstar hxstar ho
  by_cases hS : Nonempty S
  · have : Nonempty S := hS
    obtain ⟨M_hi', V_hi', hM_hi'1, hV_hi'1, hex_uniq⟩ :=
      exists_unique_stationary_of_resetRows N hWR κ o xstar hxstar ho hRR
    obtain ⟨ε, a, hε_pos, ha_pos, hbox_ev⟩ :=
      bounded_box_boundary_exclusion N hWR κ o xstar hxstar ho M_hi' (by linarith)
    set lo : ℝ := min ε M_hi'
    have hlo_pos : 0 < lo := lt_min hε_pos (by linarith)
    have hlo_le_hi : lo ≤ M_hi' := min_le_right _ _
    set c0 : ℝ := min a (M_hi' / 4)
    have hc0_pos : 0 < c0 := lt_min ha_pos (by linarith)
    set c : ℝ := c0 / 2
    have hc_pos : 0 < c := half_pos hc0_pos
    refine ⟨lo, M_hi', c, hlo_pos, hlo_le_hi, hc_pos, ?_⟩
    filter_upwards [hbox_ev, eventually_ge_atTop (max V_hi' (2 * Real.log 2 / c0 + 1))] with V hbox hV_ge
    obtain ⟨hV, hbox_bound⟩ := hbox
    have hV_hi'_le : V_hi' ≤ V := le_trans (le_max_left _ _) hV_ge
    obtain ⟨p, hp_inv, hp_cme, hp_uniq, hp_tail⟩ := hex_uniq V hV hV_hi'_le
    refine ⟨hV, ⟨p, hp_inv⟩, fun μ hμ => ?_⟩
    rw [hp_uniq μ hμ]
    -- Split `outsideMass p V lo M_hi' ≤ boxBoundaryMass p V M_hi' ε + upperTail p V M_hi'`
    have hsum_box : Summable (fun n : S → ℕ =>
        if (∀ q, (n q : ℝ) ≤ M_hi' * V) ∧ (∃ q, (n q : ℝ) / V < ε) then p n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact hp_inv.1 n; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact hp_inv.1 n) hp_inv.2.1.summable
    have hsum_tail : Summable (fun n : S → ℕ =>
        if M_hi' * V < (totalMass n : ℝ) then p n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact hp_inv.1 n; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact hp_inv.1 n) hp_inv.2.1.summable
    have hsum_out : Summable (fun n : S → ℕ =>
        if ∃ i, (n i : ℝ) / V < lo ∨ M_hi' < (n i : ℝ) / V then p n else 0) :=
      Summable.of_nonneg_of_le (fun n => by split_ifs; exact hp_inv.1 n; exact le_rfl)
        (fun n => by split_ifs; exact le_rfl; exact hp_inv.1 n) hp_inv.2.1.summable
    have hpt : ∀ n : S → ℕ,
        (if ∃ i, (n i : ℝ) / V < lo ∨ M_hi' < (n i : ℝ) / V then p n else 0) ≤
        (if (∀ q, (n q : ℝ) ≤ M_hi' * V) ∧ (∃ q, (n q : ℝ) / V < ε) then p n else 0) +
        (if M_hi' * V < (totalMass n : ℝ) then p n else 0) := by
      intro n
      by_cases hout : ∃ i, (n i : ℝ) / V < lo ∨ M_hi' < (n i : ℝ) / V
      · rw [ite_eq_left_iff.mpr fun h => absurd hout h]
        by_cases hmass : M_hi' * V < (totalMass n : ℝ)
        · rw [ite_eq_left_iff.mpr fun h => absurd hmass h]
          have hnn : 0 ≤ (if (∀ q, (n q : ℝ) ≤ M_hi' * V) ∧ (∃ q, (n q : ℝ) / V < ε) then p n else 0) := by
            split_ifs; exact hp_inv.1 n; exact le_rfl
          linarith
        · push Not at hmass
          have hall_le : ∀ q, (n q : ℝ) ≤ M_hi' * V := fun q => by
            have hq : n q ≤ totalMass n :=
              Finset.single_le_sum (f := fun s => n s) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
            have hq_r : (n q : ℝ) ≤ (totalMass n : ℝ) := by exact_mod_cast hq
            linarith
          have hex_lt : ∃ q, (n q : ℝ) / V < ε := by
            obtain ⟨i, hi | hi⟩ := hout
            · exact ⟨i, lt_of_lt_of_le hi (min_le_left _ _)⟩
            · exfalso
              have := (div_le_iff₀ hV).mpr (hall_le i)
              linarith
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hall_le, hex_lt⟩ h]
          have hnn : 0 ≤ (if M_hi' * V < (totalMass n : ℝ) then p n else 0) := by
            split_ifs; exact hp_inv.1 n; exact le_rfl
          linarith
      · rw [ite_eq_right_iff.mpr fun h => absurd h hout]
        exact add_nonneg (by split_ifs; exact hp_inv.1 n; exact le_rfl)
          (by split_ifs; exact hp_inv.1 n; exact le_rfl)
    have hout_le : outsideMass p V lo M_hi' ≤
        boxBoundaryMass p V M_hi' ε +
        ∑' n : S → ℕ, (if M_hi' * V < (totalMass n : ℝ) then p n else 0) := by
      unfold outsideMass boxBoundaryMass
      rw [← hsum_box.tsum_add hsum_tail]
      exact hsum_out.tsum_le_tsum hpt (hsum_box.add hsum_tail)
    have hbox_le := hbox_bound p hp_inv.1 hp_inv.2.1 hp_inv.2.2.1 hp_cme
    have htail_le := hp_tail M_hi' le_rfl
    have he1 : Real.exp (-a * V) ≤ Real.exp (-c0 * V) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_left a (M_hi' / 4)])
    have he2 : Real.exp (-(M_hi' / 4) * V) ≤ Real.exp (-c0 * V) :=
      Real.exp_le_exp.mpr (by nlinarith [min_le_right a (M_hi' / 4)])
    have h2_le : 2 * Real.exp (-c0 * V) ≤ Real.exp (-c * V) := by
      have hlog2 : Real.log 2 ≤ c * V := by
        have hV_log : 2 * Real.log 2 / c0 ≤ V := by
          have := le_max_right V_hi' (2 * Real.log 2 / c0 + 1); linarith
        have := mul_le_mul_of_nonneg_left hV_log hc0_pos.le
        rw [mul_div_cancel₀ _ hc0_pos.ne'] at this
        dsimp only [c]; linarith
      have h2exp : (2 : ℝ) ≤ Real.exp (c * V) := by
        calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp (c * V) := Real.exp_le_exp.mpr hlog2
      calc 2 * Real.exp (-c0 * V)
          ≤ Real.exp (c * V) * Real.exp (-c0 * V) := mul_le_mul_of_nonneg_right h2exp (Real.exp_pos _).le
        _ = Real.exp (-c * V) := by rw [← Real.exp_add]; congr 1; dsimp only [c]; ring
    linarith
  · -- Degenerate empty species type `IsEmpty S`: single state `o V`, `outsideMass = 0`.
    have : IsEmpty S := not_nonempty_iff.mp hS
    refine ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    refine ⟨hV, ?_, fun p _ => ?_⟩
    · refine ⟨fun _ => 1, fun _ => zero_le_one, ?_, fun n hnr => ?_, fun t ht m => ?_⟩
      · let _ : Unique (S → ℕ) := ⟨⟨o V⟩, fun n => funext fun q => IsEmpty.elim ‹IsEmpty S› q⟩
        simp [hasSum_unique]
      · exfalso; apply hnr
        have : n = o V := funext fun q => IsEmpty.elim ‹IsEmpty S› q
        rw [this]; exact Relation.ReflTransGen.refl
      · let _ : Unique (S → ℕ) := ⟨⟨o V⟩, fun n => funext fun q => IsEmpty.elim ‹IsEmpty S› q⟩
        have hcme : N.IsCMEStationary (N.volumeScale κ V hV) (fun _ => 1) := by
          intro n
          unfold cmeInflow
          have hprec : ∀ r : N.R, ∀ q, (N.reaction r).target q ≤ n q := fun r q => IsEmpty.elim ‹IsEmpty S› q
          have hpred : ∀ r : N.R, N.predCount n r = n := fun r => Subsingleton.elim _ _
          rw [one_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [ite_eq_left_iff.mpr fun h => absurd (hprec r) h, hpred r, one_mul]
        exact tsum_mul_transition_of_cmeStationary N (N.volumeScale κ V hV) hcme
          (fun _ => zero_le_one) (Summable.of_finite) (fun _ => Summable.of_finite) ht m
    · unfold outsideMass
      have h0 : ∀ n : S → ℕ, (if ∃ i : S, (n i : ℝ) / V < 1 ∨ 1 < (n i : ℝ) / V then p n else 0) = 0 := by
        intro n; rw [ite_eq_right_iff]; rintro ⟨i, _⟩; exact IsEmpty.elim ‹IsEmpty S› i
      simp only [h0, tsum_zero]
      exact (Real.exp_pos _).le

end CRNT.Network.StationaryPermanence
