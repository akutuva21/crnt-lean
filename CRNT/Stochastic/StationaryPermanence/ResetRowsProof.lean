/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CRNT.Stochastic.StationaryPermanence.ResetRows
import CRNT.Stochastic.StationaryPermanence.SharpTails.FiniteTest
import CRNT.Stochastic.StationaryPermanence.SharpTails.JumpModes
import CRNT.Stochastic.StationaryPermanence.SharpTails.JumpBox
import CRNT.Stochastic.StationaryPermanence.SharpTails.Reset

/-!
# Proof of `ResetRowsHypothesis` (Step E) for all weakly reversible networks

Discharges `ResetRowsHypothesis N κ` for every finite weakly reversible chemical reaction network `N`
with positive rate constants `κ`, using the ported auxiliary two-mode test (`SharpTails.FiniteTest`,
`SharpTails.JumpModes`, `SharpTails.JumpReserve`, `SharpTails.Reset`) from
*Sharp Concentration Tails* (Theorem 3.1 and §3.1).
-/

open Finset Real
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

section Helpers

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Reindex a count vector along `eS : S ≃ Fin d`. -/
private def toFin (eS : S ≃ Fin (Fintype.card S)) (n : S → ℕ) : Fin (Fintype.card S) → ℕ :=
  fun i => n (eS.symm i)

/-- Inverse reindexing from `Fin d → ℕ` to `S → ℕ`. -/
private def ofFin (eS : S ≃ Fin (Fintype.card S)) (x : Fin (Fintype.card S) → ℕ) : S → ℕ :=
  fun s => x (eS s)

private lemma toFin_ofFin (eS : S ≃ Fin (Fintype.card S)) (x : Fin (Fintype.card S) → ℕ) :
    toFin eS (ofFin eS x) = x := by
  funext i; simp [toFin, ofFin]

private lemma ofFin_toFin (eS : S ≃ Fin (Fintype.card S)) (n : S → ℕ) :
    ofFin eS (toFin eS n) = n := by
  funext s; simp [toFin, ofFin]

private lemma countStock_toFin (eS : S ≃ Fin (Fintype.card S)) (n : S → ℕ) :
    SharpTailsProofs.countStock (toFin eS n) = totalMass n := by
  unfold SharpTailsProofs.countStock totalMass toFin
  exact Equiv.sum_comp eS.symm n

private lemma toFin_update (eS : S ≃ Fin (Fintype.card S)) (n : S → ℕ) (q : S) (v : ℕ) :
    toFin eS (Function.update n q v) = Function.update (toFin eS n) (eS q) v := by
  funext i
  simp only [toFin, Function.update]
  by_cases h : eS.symm i = q
  · have hi : i = eS q := by rw [← h, Equiv.apply_symm_apply]
    simp [h, hi]
  · have hi : i ≠ eS q := fun he => h (by rw [he, Equiv.symm_apply_apply])
    simp [h, hi]

private lemma toFin_zero (eS : S ≃ Fin (Fintype.card S)) :
    toFin eS (0 : S → ℕ) = 0 := rfl

private lemma jumpCycles_of_weaklyReversible (N : Network S) (hWR : N.WeaklyReversible)
    (eS : S ≃ Fin (Fintype.card S)) :
    SharpTailsProofs.jumpCycles
      (fun r : N.R => toFin eS (N.reaction r).source)
      (fun r : N.R => toFin eS (N.reaction r).target) := by
  intro r
  refine Relation.ReflTransGen.lift (toFin eS) ?_ _ _ (hWR r)
  rintro _ _ ⟨i, rfl, rfl⟩
  exact ⟨i, rfl, rfl⟩

/-- Exact match between CRNT volume-scaled mass-action rate and `SharpTailsProofs.jumpRate`. -/
private lemma stochasticRate_eq_jumpRate (N : Network S) (κ : N.RateConstants)
    (eS : S ≃ Fin (Fintype.card S)) {V : ℝ} (hV : 0 < V)
    (a : N.R → ℝ) (n : S → ℕ) (r : N.R) :
    a r * N.stochasticMassActionRate (N.volumeScale κ V hV) n r =
      SharpTailsProofs.jumpRate V (fun r' => toFin eS (N.reaction r').source)
        (fun r' => a r' * κ.k r') (toFin eS n) r := by
  rw [N.stochasticRate_volumeScale κ hV n r]
  unfold Network.densRate SharpTailsProofs.jumpRate SharpTailsProofs.jumpScale
  rw [countStock_toFin]
  unfold totalMass
  have hprod :
      (∏ s : S, ((n s).descFactorial ((N.reaction r).source s) : ℝ) / V ^ ((N.reaction r).source s)) =
      (∏ i : Fin (Fintype.card S),
          (((toFin eS n i).descFactorial (toFin eS (N.reaction r).source i) : ℝ))) /
        V ^ (∑ s : S, (N.reaction r).source s) := by
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact (Equiv.prod_comp eS.symm (fun s => ((n s).descFactorial ((N.reaction r).source s) : ℝ))).symm
  rw [hprod]
  ring

/-- On enabled reactions, `fireCount` matches `jumpDest`; on disabled reactions, the rate vanishes. -/
private lemma drift_eq_perturbed_sum (N : Network S) (κ : N.RateConstants)
    (eS : S ≃ Fin (Fintype.card S)) {V : ℝ} (hV : 0 < V)
    (a : N.R → ℝ) (n : S → ℕ) (D : (S → ℕ) → ℝ) :
    (∑ r : N.R, a r * N.stochasticMassActionRate (N.volumeScale κ V hV) n r *
        (D (N.fireCount n r) - D n)) =
      SharpTailsProofs.drift
        (SharpTailsProofs.jumpRate V (fun r' => toFin eS (N.reaction r').source)
          (fun r' => a r' * κ.k r'))
        (SharpTailsProofs.jumpDest
          (fun r' => toFin eS (N.reaction r').source)
          (fun r' => toFin eS (N.reaction r').target))
        (fun x => D (ofFin eS x)) (toFin eS n) := by
  unfold SharpTailsProofs.drift
  refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only
  rw [stochasticRate_eq_jumpRate N κ eS hV a n r, ofFin_toFin]
  by_cases hen : N.Enabled n r
  · congr 2
    unfold Network.fireCount SharpTailsProofs.jumpDest
    rw [dif_pos hen]
    congr 1
    funext s
    simp [ofFin, toFin]
  · have hnot : ¬ toFin eS (N.reaction r).source ≤ toFin eS n := by
      intro hle
      apply hen
      intro s
      have := hle (eS s)
      simpa [toFin] using this
    have hz : SharpTailsProofs.jumpRate V (fun r' => toFin eS (N.reaction r').source)
        (fun r' => a r' * κ.k r') (toFin eS n) r = 0 := by
      unfold SharpTailsProofs.jumpRate
      rw [SharpTailsProofs.jumpScale_disabled V _ _ hnot, mul_zero]
    rw [hz, zero_mul, zero_mul]

private lemma totalMass_update_sub_one (n : S → ℕ) (s : S) (hs : 1 ≤ n s) :
    totalMass n = totalMass (Function.update n s (n s - 1)) + 1 := by
  unfold totalMass
  have h1 := Finset.add_sum_erase Finset.univ n (Finset.mem_univ s)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update n s (n s - 1)) (Finset.mem_univ s)
  have h3 : ∑ x ∈ Finset.univ.erase s, Function.update n s (n s - 1) x =
      ∑ x ∈ Finset.univ.erase s, n x :=
    Finset.sum_congr rfl fun x hx => Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
  simp only [Function.update_self] at h2
  omega

/-- Simple polynomial upper bound on the total exit rate for `totalMass n ≤ N_tot` (`V ≥ 1`, `N_tot ≥ 1`). -/
private lemma exitRate_le_poly (N : Network S) (κ : N.RateConstants) {V : ℝ} (hV1 : 1 ≤ V)
    {N_tot q : ℕ} (hN1 : 1 ≤ N_tot) (hq : ∀ r : N.R, N.srcMol r ≤ q)
    {n : S → ℕ} (hn : totalMass n ≤ N_tot) :
    (∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V (by linarith)) n r) ≤
      (∑ r : N.R, κ.k r) * V * (N_tot : ℝ) ^ q := by
  have hV : 0 < V := by linarith
  have hNpos : (1 : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hN1
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [N.stochasticRate_volumeScale κ hV n r]
  unfold Network.densRate
  have hprod :
      (∏ s : S, ((n s).descFactorial ((N.reaction r).source s) : ℝ) / V ^ ((N.reaction r).source s)) ≤
        (N_tot : ℝ) ^ q := by
    have h1 :
        (∏ s : S, ((n s).descFactorial ((N.reaction r).source s) : ℝ) / V ^ ((N.reaction r).source s)) ≤
          ∏ s : S, (N_tot : ℝ) ^ ((N.reaction r).source s) := by
      refine Finset.prod_le_prod₀ (fun s _ => by positivity) (fun s _ => ?_)
      have hns : (n s : ℝ) ≤ (N_tot : ℝ) := by
        exact_mod_cast (Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)).trans hn
      have hdesc : ((n s).descFactorial ((N.reaction r).source s) : ℝ) ≤ (N_tot : ℝ) ^ ((N.reaction r).source s) :=
        le_trans (by exact_mod_cast Nat.descFactorial_le_pow _ _)
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hns _)
      have hVpow : (1 : ℝ) ≤ V ^ ((N.reaction r).source s) := one_le_pow₀ hV1
      exact div_le_of_le_mul₀ (by positivity) (by positivity)
        (le_trans hdesc (le_mul_of_one_le_right (by positivity) hVpow))
    refine h1.trans ?_
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_right₀ hNpos (hq r)
  calc V * (κ.k r * ∏ s : S, ((n s).descFactorial ((N.reaction r).source s) : ℝ) / V ^ ((N.reaction r).source s))
      = κ.k r * V * ∏ s : S, ((n s).descFactorial ((N.reaction r).source s) : ℝ) / V ^ ((N.reaction r).source s) := by ring
    _ ≤ κ.k r * V * (N_tot : ℝ) ^ q :=
        mul_le_mul_of_nonneg_left hprod (mul_nonneg (κ.positive r).le hV.le)

end Helpers

set_option maxHeartbeats 800000 in
/-- **Step E discharged unconditionally**: every finite weakly reversible mass-action network `N`
with positive rate constants `κ` satisfies `ResetRowsHypothesis N κ`. -/
theorem resetRowsHypothesis_of_weaklyReversible {S : Type} [DecidableEq S] [Fintype S]
    (N : Network S) (hWR : N.WeaklyReversible) (κ : N.RateConstants) :
    ResetRowsHypothesis N κ := by
  classical
  let eS : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let d : ℕ := Fintype.card S
  let y : N.R → Fin d → ℕ := fun r => toFin eS (N.reaction r).source
  let z : N.R → Fin d → ℕ := fun r => toFin eS (N.reaction r).target
  let q : ℕ := max 1 (Finset.univ.sup fun r : N.R =>
    max (SharpTailsProofs.countStock (y r)) (SharpTailsProofs.countStock (z r)))
  have hq : 1 ≤ q := le_max_left _ _
  have hy : ∀ r : N.R, SharpTailsProofs.countStock (y r) ≤ q := fun r =>
    le_trans (le_max_left _ _)
      (le_trans (Finset.le_sup (f := fun r' : N.R =>
        max (SharpTailsProofs.countStock (y r')) (SharpTailsProofs.countStock (z r')))
        (Finset.mem_univ r)) (le_max_right _ _))
  have hz : ∀ r : N.R, SharpTailsProofs.countStock (z r) ≤ q := fun r =>
    le_trans (le_max_right _ _)
      (le_trans (Finset.le_sup (f := fun r' : N.R =>
        max (SharpTailsProofs.countStock (y r')) (SharpTailsProofs.countStock (z r')))
        (Finset.mem_univ r)) (le_max_right _ _))
  have hsrcMol_le : ∀ r : N.R, N.srcMol r ≤ q := fun r => by
    have h1 := hy r
    rwa [countStock_toFin] at h1
  -- Rate perturbation box `[(1 - ρ) κ_r, (1 + ρ) κ_r]` with `ρ = 1 / 2`.
  let ρ : ℝ := 1 / 2
  let lo : N.R → ℝ := fun r => (1 - ρ) * κ.k r
  let hi : N.R → ℝ := fun r => (1 + ρ) * κ.k r
  let loSet : Finset ℝ := insert 1 (Finset.univ.image lo)
  let hiSet : Finset ℝ := insert 1 (Finset.univ.image hi)
  let α : ℝ := loSet.min' (Finset.insert_nonempty _ _)
  let C : ℝ := hiSet.max' (Finset.insert_nonempty _ _)
  have hα_pos : 0 < α := by
    rw [Finset.lt_min'_iff]
    intro v hv
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact zero_lt_one
    · obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hv'
      have := κ.positive r
      dsimp only [lo, ρ]; linarith
  have hα_le1 : α ≤ 1 := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have hC_ge1 : 1 ≤ C := Finset.le_max' _ _ (Finset.mem_insert_self _ _)
  have hlo_ge_α : ∀ r, α ≤ lo r := fun r =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  have hhi_le_C : ∀ r, hi r ≤ C := fun r =>
    Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  -- Apply Theorem 3.1 (`uniform_finite_test`) to the lifted weakly reversible graph.
  have hcyc := SharpTailsProofs.jump_lift_cycles (q := q)
    (jumpCycles_of_weaklyReversible N hWR eS)
  have hdeg := SharpTailsProofs.jump_degree (y := y) (z := z) hq hy hz
  obtain ⟨ε₀, hε₀, htest_all⟩ :=
    SharpTailsProofs.uniform_finite_test
      (SharpTailsProofs.jumpLiftA q y) (SharpTailsProofs.jumpLiftB q z)
      SharpTailsProofs.jumpLiftIn SharpTailsProofs.jumpLiftOut (2 * q + 2) hcyc hdeg
  let θ : ℝ := 1 - min ε₀ 1 / 2
  have hθ_pos : 0 < θ := by
    have : min ε₀ 1 ≤ 1 := min_le_right _ _
    dsimp only [θ]; linarith
  have hθ_lt1 : θ < 1 := by
    have : 0 < min ε₀ 1 := lt_min hε₀ zero_lt_one
    dsimp only [θ]; linarith
  have hθ_gt : 1 - ε₀ < θ := by
    have : min ε₀ 1 ≤ ε₀ := min_le_left _ _
    have : 0 < min ε₀ 1 := lt_min hε₀ zero_lt_one
    dsimp only [θ]; linarith
  obtain ⟨r_box, hr_box, hbox⟩ := SharpTailsProofs.jump_log_box q α C hα_pos hC_ge1
  obtain ⟨X₀, htest⟩ := htest_all θ hθ_gt hθ_lt1 r_box hr_box
  -- Uniform thresholds and polynomial constants.
  let R_min : ℝ := max (max 2 (max (q : ℝ) (Real.exp X₀))) ((Nat.factorial (2 * q) : ℝ) + 1)
  let C_exp : ℝ := (d : ℝ) + 2
  let C_base : ℝ := (d : ℝ) + 2
  let K_sum : ℝ := ∑ r : N.R, κ.k r
  have hK_nn : 0 ≤ K_sum := Finset.sum_nonneg fun r _ => (κ.positive r).le
  let C_poly : ℝ :=
    (Nat.factorial (2 * q + 1) : ℝ) +
    ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) +
    2 * (8 : ℝ) ^ (2 * q) * K_sum +
    2 * (8 : ℝ) ^ (2 * q) + 1
  let deg_poly : ℕ := 3 * q
  have hC_poly_ge1 : 1 ≤ C_poly := by
    dsimp only [C_poly]
    have h1 : (0 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) * K_sum := by positivity
    have h4 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) := by positivity
    linarith
  have hC_poly_pos : 0 < C_poly := by linarith
  have hC_28 : 2 * (8 : ℝ) ^ (2 * q) ≤ C_poly := by
    dsimp only [C_poly]
    have h1 : (0 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) * K_sum := by positivity
    linarith
  have hC_fac : (Nat.factorial (2 * q + 1) : ℝ) ≤ C_poly := by
    dsimp only [C_poly]
    have h2 : (0 : ℝ) ≤ ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) * K_sum := by positivity
    have h4 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) := by positivity
    linarith
  have hC_d8 : ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) ≤ C_poly := by
    dsimp only [C_poly]
    have h1 : (0 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by positivity
    have h3 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) * K_sum := by positivity
    have h4 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) := by positivity
    linarith
  have hC_sum : 2 * (8 : ℝ) ^ (2 * q) * K_sum + 1 ≤ C_poly := by
    dsimp only [C_poly]
    have h1 : (0 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ ((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q) := by positivity
    have h4 : (0 : ℝ) ≤ 2 * (8 : ℝ) ^ (2 * q) := by positivity
    linarith
  refine ⟨ρ, θ, R_min, C_exp, C_base, C_poly, deg_poly,
    by norm_num [ρ], by norm_num [ρ], hθ_pos, hθ_lt1,
    le_trans (le_max_left _ _) (le_max_left _ _),
    by positivity, by dsimp only [C_base]; linarith [Nat.cast_nonneg (α := ℝ) d],
    hC_poly_ge1, ?_⟩
  -- Construct `ResetRowsData` for arbitrary `V ≥ 1` and `N_tot ≥ R_min * V`.
  intro V hV1 N_tot hN_ge
  have hV : 0 < V := by linarith
  let R : ℝ := (N_tot : ℝ) / V
  have hR_ge_Rmin : R_min ≤ R := (le_div_iff₀ hV).mpr hN_ge
  have hR_ge2 : 2 ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR_ge_Rmin
  have hR_ge1 : 1 ≤ R := by linarith
  have hR_pos : 0 < R := by linarith
  have hqR : (q : ℝ) ≤ R :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR_ge_Rmin
  have hX_ge : X₀ ≤ Real.log R := by
    refine (Real.le_log_iff_exp_le hR_pos).mpr ?_
    exact le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hR_ge_Rmin
  have hfact_le_R : (Nat.factorial (2 * q) : ℝ) ≤ R := by
    have : (Nat.factorial (2 * q) : ℝ) + 1 ≤ R := le_trans (le_max_right _ _) hR_ge_Rmin
    linarith
  have hRV_eq : R * V = (N_tot : ℝ) := div_mul_cancel₀ _ hV.ne'
  have hN_ge_2V : 2 * V ≤ (N_tot : ℝ) := by nlinarith
  have hN_pos_r : 0 < (N_tot : ℝ) := by linarith
  have hN1 : 1 ≤ N_tot := by
    have : (1 : ℝ) ≤ (N_tot : ℝ) := by linarith
    exact_mod_cast this
  -- Instantiate Theorem 3.1 test function at `X = log R`.
  obtain ⟨f, hf_pos, hf_row⟩ := htest (Real.log R) hX_ge
  let N_res : ℕ := ⌈8 * R * V⌉₊
  have hN_res_eq : N_res = 8 * N_tot := by
    dsimp only [N_res]
    rw [show 8 * R * V = ((8 * N_tot : ℕ) : ℝ) by push_cast; linarith [hRV_eq]]
    exact Nat.ceil_natCast (8 * N_tot)
  have hN_res_cast : (N_res : ℝ) = 8 * (N_tot : ℝ) := by
    rw [hN_res_eq]; push_cast; ring
  have hN_res_pos : 0 < (N_res : ℝ) := by rw [hN_res_cast]; positivity
  let Z : ℕ := ⌈(N_res : ℝ) ^ 2 / V⌉₊
  let w_nat : ℕ := ⌈Real.exp (Real.sqrt (N_tot : ℝ))⌉₊
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (N_tot : ℝ)) :=
    Real.one_le_exp (Real.sqrt_nonneg _)
  have hw_ge_exp : Real.exp (Real.sqrt (N_tot : ℝ)) ≤ (w_nat : ℝ) := Nat.le_ceil _
  have hw_le_2exp : (w_nat : ℝ) ≤ 2 * Real.exp (Real.sqrt (N_tot : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (Real.exp_pos (Real.sqrt (N_tot : ℝ))).le
    dsimp only [w_nat]; linarith
  have hw_ge1 : 1 ≤ w_nat := by
    have : (1 : ℝ) ≤ (w_nat : ℝ) := le_trans hexp_ge1 hw_ge_exp
    exact_mod_cast this
  have hw_pos : 0 < (w_nat : ℝ) := by exact_mod_cast (show 0 < w_nat by omega)
  -- Normalized `(D, E)` and switch rates `lam_sw`, `r_sw`.
  let E0 : ℝ := f (SharpTailsProofs.jumpStock q N_res Z w_nat false 0)
  have hE0_pos : 0 < E0 := hf_pos _
  let D : (S → ℕ) → ℝ := fun n =>
    f (SharpTailsProofs.jumpStock q N_res Z w_nat true (toFin eS n)) / E0
  let E : (S → ℕ) → ℝ := fun n =>
    f (SharpTailsProofs.jumpStock q N_res Z w_nat false (toFin eS n)) / E0
  have hD_pos : ∀ n, 0 < D n := fun n => div_pos (hf_pos _) hE0_pos
  have hE_pos : ∀ n, 0 < E n := fun n => div_pos (hf_pos _) hE0_pos
  have hE_zero : E 0 = 1 := by
    dsimp only [E, E0]
    rw [toFin_zero, div_self hE0_pos.ne']
  let lam_sw : ℝ := (Nat.factorial (2 * q + 1) : ℝ) * V / ((w_nat : ℝ) * (N_res : ℝ) ^ (2 * q))
  let r_sw : ℝ := (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) * V / ((w_nat : ℝ) * (N_res : ℝ) ^ (2 * q))
  have hlam_pos : 0 < lam_sw := by
    dsimp only [lam_sw]
    have hfac : (0 : ℝ) < (Nat.factorial (2 * q + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
    positivity
  have hpow_le_poly : (N_tot : ℝ) ^ (2 * q) ≤ ((N_tot : ℝ) + 1) ^ deg_poly := by
    have h1 : (N_tot : ℝ) ^ (2 * q) ≤ ((N_tot : ℝ) + 1) ^ (2 * q) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have h2 : ((N_tot : ℝ) + 1) ^ (2 * q) ≤ ((N_tot : ℝ) + 1) ^ deg_poly :=
      pow_le_pow_right₀ (by linarith) (by dsimp only [deg_poly]; omega)
    exact h1.trans h2
  have hpow_le_poly1 : (N_tot : ℝ) ^ (2 * q + 1) ≤ ((N_tot : ℝ) + 1) ^ deg_poly := by
    have h1 : (N_tot : ℝ) ^ (2 * q + 1) ≤ ((N_tot : ℝ) + 1) ^ (2 * q + 1) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    have h2 : ((N_tot : ℝ) + 1) ^ (2 * q + 1) ≤ ((N_tot : ℝ) + 1) ^ deg_poly :=
      pow_le_pow_right₀ (by linarith) (by dsimp only [deg_poly]; omega)
    exact h1.trans h2
  have hlam_lo :
      V / (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) ≤ lam_sw := by
    dsimp only [lam_sw]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * q + 1)
    have hden : (w_nat : ℝ) * (N_res : ℝ) ^ (2 * q) ≤
        Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) := by
      rw [hN_res_cast, mul_pow]
      calc (w_nat : ℝ) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))
          ≤ (2 * Real.exp (Real.sqrt (N_tot : ℝ))) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q)) :=
            mul_le_mul_of_nonneg_right hw_le_2exp (by positivity)
        _ = Real.exp (Real.sqrt (N_tot : ℝ)) * ((2 * (8 : ℝ) ^ (2 * q)) * (N_tot : ℝ) ^ (2 * q)) := by ring
        _ ≤ Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact mul_le_mul hC_28 hpow_le_poly (by positivity) hC_poly_pos.le
    calc V / (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly))
        ≤ V / ((w_nat : ℝ) * (N_res : ℝ) ^ (2 * q)) :=
          div_le_div_of_nonneg_left hV.le (by positivity) hden
      _ ≤ (Nat.factorial (2 * q + 1) : ℝ) * V / ((w_nat : ℝ) * (N_res : ℝ) ^ (2 * q)) :=
          div_le_div_of_nonneg_right (le_mul_of_one_le_left hV.le hfac1) (by positivity)
  have hlam_hi :
      lam_sw ≤ (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) * V / Real.exp (Real.sqrt (N_tot : ℝ)) := by
    dsimp only [lam_sw]
    have hNres_pow1 : (1 : ℝ) ≤ (N_res : ℝ) ^ (2 * q) :=
      one_le_pow₀ (by rw [hN_res_cast]; linarith)
    have hden : Real.exp (Real.sqrt (N_tot : ℝ)) ≤ (w_nat : ℝ) * (N_res : ℝ) ^ (2 * q) :=
      le_trans hw_ge_exp (le_mul_of_one_le_right hw_pos.le hNres_pow1)
    have hnum : (Nat.factorial (2 * q + 1) : ℝ) * V ≤
        (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) * V := by
      refine mul_le_mul_of_nonneg_right ?_ hV.le
      have hpoly1 : (1 : ℝ) ≤ ((N_tot : ℝ) + 1) ^ deg_poly := one_le_pow₀ (by linarith)
      exact le_trans hC_fac (le_mul_of_one_le_right hC_poly_pos.le hpoly1)
    exact div_le_div₀ (by positivity) hnum (Real.exp_pos _) hden
  -- Helper: every `n` with `totalMass n ≤ N_tot` fits inside `⌊R * V + q⌋₊` and has valid reserve room.
  have hfit : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      SharpTailsProofs.countStock (toFin eS n) ≤ ⌊R * V + q⌋₊ := fun n hn => by
    rw [countStock_toFin]
    refine Nat.le_floor ?_
    have : (totalMass n : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hn
    linarith [hRV_eq, Nat.cast_nonneg (α := ℝ) q]
  have hcorr : ∀ n : S → ℕ, totalMass n ≤ N_tot → ∀ i ≤ q,
      0 < SharpTailsProofs.jumpCorr q N_res Z (SharpTailsProofs.countStock (toFin eS n)) i V :=
    fun n hn i hi =>
      lt_of_lt_of_le (by positivity)
        (SharpTailsProofs.reserveCorr_bounds hV1 hR_ge1 hqR rfl rfl (hfit n hn) hi).1
  -- Perturbed generator inequality `hrow`.
  have hrow : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      ∀ a : N.R → ℝ, (∀ r, 1 - ρ ≤ a r ∧ a r ≤ 1 + ρ) →
        (∑ r : N.R, a r * N.stochasticMassActionRate (N.volumeScale κ V hV) n r *
            (D (N.fireCount n r) - D n)) + lam_sw * (E n - D n) ≤ 0 := by
    intro n hn a ha
    let k : N.R → ℝ := fun r => a r * κ.k r
    have hk_box : ∀ r, α ≤ k r ∧ k r ≤ C := fun r => by
      have hkpos := κ.positive r
      exact ⟨le_trans (hlo_ge_α r) (mul_le_mul_of_nonneg_right (ha r).1 hkpos.le),
        le_trans (mul_le_mul_of_nonneg_right (ha r).2 hkpos.le) (hhi_le_C r)⟩
    have hcoeff := SharpTailsProofs.jump_coeff_box hq hα_le1 hC_ge1 hr_box hbox
      hV1 hR_ge1 hqR rfl rfl (hfit n hn) y hy k hk_box
    have hroom := SharpTailsProofs.reserveRoom hV1 hR_ge1 hqR (show N_res = _ from rfl) (hfit n hn)
    have hsim := SharpTailsProofs.jump_simulated (toFin eS n) y z k (Real.log R) (θ * Real.log R) f
      hroom.1 hy hz hw_ge1 hV hN_res_pos (hcorr n hn)
      (hf_row (SharpTailsProofs.jumpStock q N_res Z w_nat true (toFin eS n)) _ hcoeff)
    dsimp only at hsim
    -- Divide `hsim` by `E0 > 0` and rewrite `drift` in CRNT coordinates.
    have hdiv := div_nonpos_of_nonpos_of_nonneg hsim hE0_pos.le
    rw [add_div, mul_div_assoc, sub_div] at hdiv
    have hdrift_div :
        SharpTailsProofs.drift (SharpTailsProofs.jumpRate V y k) (SharpTailsProofs.jumpDest y z)
          (fun x => f (SharpTailsProofs.jumpStock q N_res Z w_nat true x)) (toFin eS n) / E0 =
        SharpTailsProofs.drift (SharpTailsProofs.jumpRate V y k) (SharpTailsProofs.jumpDest y z)
          (fun x => D (ofFin eS x)) (toFin eS n) := by
      unfold SharpTailsProofs.drift
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [D]
      rw [toFin_ofFin, toFin_ofFin, mul_div_assoc, sub_div]
    rw [hdrift_div, ← drift_eq_perturbed_sum N κ eS hV a n D] at hdiv
    exact hdiv
  -- Reset-mode inequality for every `totalMass n ≤ N_tot`.
  let t : ℝ := ((N_tot : ℝ) / V) ^ θ
  have ht_eq : Real.exp (θ * Real.log R) = t := by
    dsimp only [t, R]
    rw [Real.rpow_def_of_pos hR_pos, mul_comm]
  have ht_pos : 0 < t := by rw [← ht_eq]; exact Real.exp_pos _
  have hr_sw_le_N : r_sw ≤ (N_tot : ℝ) := by
    dsimp only [r_sw]
    have hw12 : (w_nat : ℝ) + 1 ≤ 2 * (w_nat : ℝ) := by
      have : (1 : ℝ) ≤ (w_nat : ℝ) := by exact_mod_cast hw_ge1
      linarith
    have hNres2 : (8 * (N_tot : ℝ)) ^ 2 ≤ (N_res : ℝ) ^ (2 * q) := by
      rw [hN_res_cast]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have hnum : (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) * V ≤
        (N_tot : ℝ) * (2 * (w_nat : ℝ)) * (N_tot : ℝ) := by
      have hfacN : (Nat.factorial (2 * q) : ℝ) ≤ (N_tot : ℝ) := by
        have hRN : R ≤ (N_tot : ℝ) := div_le_self (Nat.cast_nonneg _) hV1
        exact hfact_le_R.trans hRN
      have hVN : V ≤ (N_tot : ℝ) := by linarith
      have h1 : (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) ≤ (N_tot : ℝ) * (2 * (w_nat : ℝ)) :=
        mul_le_mul hfacN hw12 (by positivity) (by positivity)
      exact mul_le_mul h1 hVN hV.le (by positivity)
    have hden : (w_nat : ℝ) * (8 * (N_tot : ℝ)) ^ 2 ≤ (w_nat : ℝ) * (N_res : ℝ) ^ (2 * q) :=
      mul_le_mul_of_nonneg_left hNres2 hw_pos.le
    calc (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) * V / ((w_nat : ℝ) * (N_res : ℝ) ^ (2 * q))
        ≤ (N_tot : ℝ) * (2 * (w_nat : ℝ)) * (N_tot : ℝ) / ((w_nat : ℝ) * (8 * (N_tot : ℝ)) ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 1 / 32 := by field_simp; ring
      _ ≤ (N_tot : ℝ) := by linarith
  have hreset : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      r_sw * D n +
      t * (∑ q_s : S, (n q_s : ℝ) * E (Function.update n q_s (n q_s - 1))) +
      ((N_tot : ℝ) / t) * (∑ q_s : S, E (Function.update n q_s (n q_s + 1))) ≤
        (((d : ℝ) + 2) * (N_tot : ℝ)) * E n := by
    intro n hn
    have hlo_box : ∀ r, α ≤ lo r ∧ lo r ≤ C := fun r =>
      ⟨hlo_ge_α r, le_trans (mul_le_mul_of_nonneg_right (by dsimp only [ρ]; norm_num) (κ.positive r).le) (hhi_le_C r)⟩
    have hcoeff := SharpTailsProofs.jump_coeff_box hq hα_le1 hC_ge1 hr_box hbox
      hV1 hR_ge1 hqR rfl rfl (hfit n hn) y hy lo hlo_box
    have hroom := SharpTailsProofs.reserveRoom hV1 hR_ge1 hqR (show N_res = _ from rfl) (hfit n hn)
    have hres := SharpTailsProofs.jump_reset (toFin eS n) y z lo (θ * Real.log R) f
      hroom.1 hq hw_ge1 hV hN_res_pos hR_pos (hcorr n hn)
      (hf_row (SharpTailsProofs.jumpStock q N_res Z w_nat false (toFin eS n)) _ hcoeff)
    dsimp only at hres
    rw [ht_eq, hRV_eq, countStock_toFin] at hres
    have hdiv := div_le_div_of_nonneg_right hres hE0_pos.le
    -- Rewrite the `Fin d` sums as `S` sums divided by `E0`.
    have hsum_dec :
        (∑ i : Fin d, ((toFin eS n i : ℝ) *
          f (SharpTailsProofs.jumpStock q N_res Z w_nat false
            (Function.update (toFin eS n) i (toFin eS n i - 1))))) / E0 =
        ∑ q_s : S, (n q_s : ℝ) * E (Function.update n q_s (n q_s - 1)) := by
      rw [Finset.sum_div, ← Equiv.sum_comp eS.symm (fun q_s => (n q_s : ℝ) * E (Function.update n q_s (n q_s - 1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [E]
      rw [toFin_update, Equiv.apply_symm_apply]
      simp only [toFin, mul_div_assoc]
    have hsum_inc :
        (∑ i : Fin d, f (SharpTailsProofs.jumpStock q N_res Z w_nat false
            (Function.update (toFin eS n) i (toFin eS n i + 1)))) / E0 =
        ∑ q_s : S, E (Function.update n q_s (n q_s + 1)) := by
      rw [Finset.sum_div, ← Equiv.sum_comp eS.symm (fun q_s => E (Function.update n q_s (n q_s + 1)))]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [E]
      rw [toFin_update, Equiv.apply_symm_apply]
      simp only [toFin]
    have hlhs :
        (r_sw * f (SharpTailsProofs.jumpStock q N_res Z w_nat true (toFin eS n)) +
          t * ∑ i : Fin d, (toFin eS n i : ℝ) *
            f (SharpTailsProofs.jumpStock q N_res Z w_nat false
              (Function.update (toFin eS n) i (toFin eS n i - 1))) +
          (N_tot : ℝ) / t * ∑ i : Fin d,
            f (SharpTailsProofs.jumpStock q N_res Z w_nat false
              (Function.update (toFin eS n) i (toFin eS n i + 1)))) / E0 =
        r_sw * D n +
          t * (∑ q_s : S, (n q_s : ℝ) * E (Function.update n q_s (n q_s - 1))) +
          ((N_tot : ℝ) / t) * (∑ q_s : S, E (Function.update n q_s (n q_s + 1))) := by
      rw [add_div, add_div, mul_div_assoc, mul_div_assoc, mul_div_assoc, hsum_dec, hsum_inc]
    rw [hlhs, mul_div_assoc] at hdiv
    refine hdiv.trans (mul_le_mul_of_nonneg_right ?_ (hE_pos n).le)
    have hmn : (totalMass n : ℝ) ≤ (N_tot : ℝ) := by exact_mod_cast hn
    linarith [hr_sw_le_N]
  -- 1. Particle-deletion inequality `hdel`.
  have hdel : ∀ n : S → ℕ, totalMass n ≤ N_tot → ∀ q_s : S, 1 ≤ n q_s →
      E (Function.update n q_s (n q_s - 1)) ≤
        (((d : ℝ) + 2) * (N_tot : ℝ) / (t * (n q_s : ℝ))) * E n := by
    intro n hn q_s hnq
    have hres := hreset n hn
    have h1 : 0 ≤ r_sw * D n := mul_nonneg (by dsimp only [r_sw]; positivity) (hD_pos n).le
    have h2 : 0 ≤ ((N_tot : ℝ) / t) * ∑ s : S, E (Function.update n s (n s + 1)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => (hE_pos _).le)
    have h3 : (n q_s : ℝ) * E (Function.update n q_s (n q_s - 1)) ≤
        ∑ s : S, (n s : ℝ) * E (Function.update n s (n s - 1)) :=
      Finset.single_le_sum (fun s _ => mul_nonneg (Nat.cast_nonneg _) (hE_pos _).le) (Finset.mem_univ q_s)
    have h4 : t * ((n q_s : ℝ) * E (Function.update n q_s (n q_s - 1))) ≤
        (((d : ℝ) + 2) * (N_tot : ℝ)) * E n := by
      have := mul_le_mul_of_nonneg_left h3 ht_pos.le
      linarith
    have hnq_pos : (0 : ℝ) < (n q_s : ℝ) := by exact_mod_cast (show 0 < n q_s by omega)
    rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos ht_pos hnq_pos)]
    linarith
  -- 2. ResetRows package for `hE_lo` and `hE_hi` via `SharpTailsProofs.reset_comparison`.
  have hResetRows : SharpTailsProofs.ResetRows totalMass (0 : S → ℕ) E N_tot t
      (((d : ℝ) + 2) * (N_tot : ℝ)) ((d : ℝ) + 2) := by
    refine ⟨?_, ?_, ?_⟩
    · intro n hn0
      funext s
      have := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      change n s = 0
      unfold totalMass at hn0
      omega
    · intro n hn_pos hn_le
      have hres := hreset n hn_le
      have h1 : 0 ≤ r_sw * D n := mul_nonneg (by dsimp only [r_sw]; positivity) (hD_pos n).le
      have h2 : 0 ≤ ((N_tot : ℝ) / t) * ∑ s : S, E (Function.update n s (n s + 1)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => (hE_pos _).le)
      have hdeath : t * (∑ i : Fin d, (toFin eS n i : ℝ) *
          E (Function.update n (eS.symm i) (n (eS.symm i) - 1))) ≤
          (((d : ℝ) + 2) * (N_tot : ℝ)) * E n := by
        have hsum_eq :
            (∑ i : Fin d, (toFin eS n i : ℝ) * E (Function.update n (eS.symm i) (n (eS.symm i) - 1))) =
            ∑ s : S, (n s : ℝ) * E (Function.update n s (n s - 1)) :=
          Equiv.sum_comp eS.symm (fun s => (n s : ℝ) * E (Function.update n s (n s - 1)))
        rw [hsum_eq]; linarith
      have hn_pos' : 0 < ∑ i : Fin d, toFin eS n i := by
        rwa [← SharpTailsProofs.countStock, countStock_toFin]
      obtain ⟨i, hi_pos, hi_le⟩ := SharpTailsProofs.choose_death (toFin eS n)
        (fun i => E (Function.update n (eS.symm i) (n (eS.symm i) - 1)))
        t ((((d : ℝ) + 2) * (N_tot : ℝ)) * E n) hn_pos' ht_pos hdeath
      refine ⟨Function.update n (eS.symm i) (n (eS.symm i) - 1), ?_, ?_⟩
      · exact totalMass_update_sub_one n (eS.symm i) hi_pos
      · rwa [← SharpTailsProofs.countStock, countStock_toFin] at hi_le
    · intro n hn_pos hn_le
      have hex : ∃ s : S, 0 < n s := by
        by_contra! h
        have h0 : totalMass n = 0 := Finset.sum_eq_zero fun s _ => Nat.eq_zero_of_le_zero (h s)
        omega
      obtain ⟨s, hs_pos⟩ := hex
      let y_n : S → ℕ := Function.update n s (n s - 1)
      have hy_mass : totalMass n = totalMass y_n + 1 :=
        totalMass_update_sub_one n s hs_pos
      have hy_le : totalMass y_n ≤ N_tot := by omega
      have hy_inc : Function.update y_n s (y_n s + 1) = n := by
        funext q_s
        by_cases hqs : q_s = s
        · subst hqs; simp [y_n]; omega
        · simp [y_n, hqs]
      have hres := hreset y_n hy_le
      have h1 : 0 ≤ r_sw * D y_n := mul_nonneg (by dsimp only [r_sw]; positivity) (hD_pos _).le
      have h2 : 0 ≤ t * ∑ q_s : S, (y_n q_s : ℝ) * E (Function.update y_n q_s (y_n q_s - 1)) :=
        mul_nonneg ht_pos.le (Finset.sum_nonneg fun q_s _ => mul_nonneg (Nat.cast_nonneg _) (hE_pos _).le)
      have h3 : E n ≤ ∑ q_s : S, E (Function.update y_n q_s (y_n q_s + 1)) := by
        rw [← hy_inc]
        exact Finset.single_le_sum (fun q_s _ => (hE_pos _).le) (Finset.mem_univ s)
      have h4 : ((N_tot : ℝ) / t) * E n ≤ (((d : ℝ) + 2) * (N_tot : ℝ)) * E y_n := by
        have := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ (N_tot : ℝ) / t)
        linarith
      refine ⟨y_n, hy_mass, ?_⟩
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ t / (N_tot : ℝ))
      have hl : t / (N_tot : ℝ) * ((N_tot : ℝ) / t * E n) = E n := by
        field_simp
      have hr : t / (N_tot : ℝ) * ((((d : ℝ) + 2) * (N_tot : ℝ)) * E y_n) =
          (((d : ℝ) + 2) * t) * E y_n := by
        field_simp
      linarith
  have hE_lo : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      t ^ (totalMass n) * Real.exp (-C_exp * (N_tot : ℝ)) ≤ E n := by
    intro n hn
    have hcomp := SharpTailsProofs.reset_comparison hResetRows ht_pos (by positivity) (by positivity)
      hE_pos 0 n (by simp [totalMass]) hn
    rw [hE_zero, show totalMass (0 : S → ℕ) = 0 by simp [totalMass], pow_zero, one_mul, mul_one] at hcomp
    have := mul_le_mul_of_nonneg_right hcomp (Real.exp_pos (-C_exp * (N_tot : ℝ))).le
    rw [mul_assoc, mul_comm (E n), ← mul_assoc, ← Real.exp_add] at this
    have hzero : (((d : ℝ) + 2) * (N_tot : ℝ)) + (-C_exp * (N_tot : ℝ)) = 0 := by
      dsimp only [C_exp]; ring
    rwa [hzero, Real.exp_zero, one_mul] at this
  have hE_hi : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      E n ≤ (C_base * t) ^ (totalMass n) := by
    intro n hn
    -- Direct induction via `hResetRows.2.2` (`E 0 = 1`).
    induction hn_m : totalMass n generalizing n with
    | zero =>
      have hn0 : n = 0 := hResetRows.1 n hn_m
      rw [hn0, hE_zero, pow_zero]
    | succ m ih =>
      obtain ⟨y_n, hy_mass, hy_le⟩ := hResetRows.2.2 n (by omega) hn
      have hym : totalMass y_n = m := by omega
      have hih := ih y_n (by omega) hym
      rw [pow_succ']
      exact hy_le.trans (mul_le_mul_of_nonneg_left hih (by positivity))
  -- 3. `w`-independent upper comparison `hD_hi : D n ≤ C_poly * (N_tot + 1)^deg_poly * E n`.
  have hD_hi : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      D n ≤ (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) * E n := by
    intro n hn
    have hres := hreset n hn
    have h1 : 0 ≤ t * ∑ s : S, (n s : ℝ) * E (Function.update n s (n s - 1)) :=
      mul_nonneg ht_pos.le (Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (hE_pos _).le)
    have h2 : 0 ≤ ((N_tot : ℝ) / t) * ∑ s : S, E (Function.update n s (n s + 1)) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ => (hE_pos _).le)
    have hrD : r_sw * D n ≤ (((d : ℝ) + 2) * (N_tot : ℝ)) * E n := by linarith
    have hr_pos : 0 < r_sw := by
      dsimp only [r_sw]
      have : (0 : ℝ) < (Nat.factorial (2 * q) : ℝ) := by exact_mod_cast Nat.factorial_pos _
      positivity
    have hr_lo : 1 / ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q)) ≤ r_sw := by
      dsimp only [r_sw]
      rw [hN_res_cast, mul_pow]
      have hfac1 : (1 : ℝ) ≤ (Nat.factorial (2 * q) : ℝ) := by
        exact_mod_cast Nat.factorial_pos (2 * q)
      have hw_le : (w_nat : ℝ) ≤ (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) * V := by
        have h1 : (w_nat : ℝ) ≤ (w_nat : ℝ) + 1 := by linarith
        have h2 : (w_nat : ℝ) + 1 ≤ (Nat.factorial (2 * q) : ℝ) * ((w_nat : ℝ) + 1) :=
          le_mul_of_one_le_left (by positivity) hfac1
        exact le_trans (h1.trans h2) (le_mul_of_one_le_right (by positivity) hV1)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hmul := mul_le_mul_of_nonneg_right hw_le (by positivity : 0 ≤ (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))
      linarith
    have hinv : 1 / r_sw ≤ (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q) := by
      rw [div_le_iff₀ hr_pos]
      have := mul_le_mul_of_nonneg_right hr_lo (by positivity : 0 ≤ (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have hD_le : D n ≤ ((((d : ℝ) + 2) * (N_tot : ℝ)) / r_sw) * E n := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hr_pos]
      linarith
    refine hD_le.trans (mul_le_mul_of_nonneg_right ?_ (hE_pos n).le)
    calc (((d : ℝ) + 2) * (N_tot : ℝ)) / r_sw
        = (((d : ℝ) + 2) * (N_tot : ℝ)) * (1 / r_sw) := by ring
      _ ≤ (((d : ℝ) + 2) * (N_tot : ℝ)) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q)) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (((d : ℝ) + 2) * (8 : ℝ) ^ (2 * q)) * (N_tot : ℝ) ^ (2 * q + 1) := by
          rw [pow_succ]; ring
      _ ≤ C_poly * ((N_tot : ℝ) + 1) ^ deg_poly :=
          mul_le_mul hC_d8 hpow_le_poly1 (by positivity) hC_poly_pos.le
  -- 4. Lower comparison `hD_lo : E n / (exp (sqrt N_tot) * C_poly * (N_tot + 1)^deg_poly) ≤ D n`.
  have hD_lo : ∀ n : S → ℕ, totalMass n ≤ N_tot →
      E n / (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) ≤ D n := by
    intro n hn
    have hr1 := hrow n hn (fun _ => 1) (fun _ => ⟨by dsimp only [ρ]; norm_num, by dsimp only [ρ]; norm_num⟩)
    simp only [one_mul] at hr1
    have hsum_drop :
        -(∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) * D n ≤
          ∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r * (D (N.fireCount n r) - D n) := by
      rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun r _ => ?_
      have hrate := N.stochasticMassActionRate_nonneg (N.volumeScale κ V hV) n r
      have hDf := (hD_pos (N.fireCount n r)).le
      nlinarith
    have hE_le_tot : lam_sw * E n ≤
        (lam_sw + ∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) * D n := by
      linarith
    have hexit := exitRate_le_poly N κ hV1 hN1 hsrcMol_le hn
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (2 * q + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_pos (2 * q + 1)
    have hratio :
        (∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) / lam_sw ≤
          2 * (8 : ℝ) ^ (2 * q) * K_sum * (N_tot : ℝ) ^ deg_poly * Real.exp (Real.sqrt (N_tot : ℝ)) := by
      have hlam_ge : V / (2 * Real.exp (Real.sqrt (N_tot : ℝ)) * (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q)) ≤ lam_sw := by
        dsimp only [lam_sw]
        rw [hN_res_cast, mul_pow]
        have hden : (w_nat : ℝ) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q)) ≤
            2 * Real.exp (Real.sqrt (N_tot : ℝ)) * (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q) := by
          have := mul_le_mul_of_nonneg_right hw_le_2exp (by positivity : 0 ≤ (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))
          linarith
        calc V / (2 * Real.exp (Real.sqrt (N_tot : ℝ)) * (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))
            ≤ V / ((w_nat : ℝ) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))) :=
              div_le_div_of_nonneg_left hV.le (by positivity) hden
          _ ≤ (Nat.factorial (2 * q + 1) : ℝ) * V / ((w_nat : ℝ) * ((8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))) :=
              div_le_div_of_nonneg_right (le_mul_of_one_le_left hV.le hfac1) (by positivity)
      calc (∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) / lam_sw
          ≤ (K_sum * V * (N_tot : ℝ) ^ q) /
              (V / (2 * Real.exp (Real.sqrt (N_tot : ℝ)) * (8 : ℝ) ^ (2 * q) * (N_tot : ℝ) ^ (2 * q))) :=
            div_le_div₀ (by positivity) hexit (by positivity) hlam_ge
        _ = 2 * (8 : ℝ) ^ (2 * q) * K_sum * ((N_tot : ℝ) ^ q * (N_tot : ℝ) ^ (2 * q)) *
              Real.exp (Real.sqrt (N_tot : ℝ)) := by field_simp
        _ = 2 * (8 : ℝ) ^ (2 * q) * K_sum * (N_tot : ℝ) ^ deg_poly *
              Real.exp (Real.sqrt (N_tot : ℝ)) := by
            rw [← pow_add, show q + 2 * q = deg_poly by dsimp only [deg_poly]; omega]
    have htot_le :
        1 + (∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) / lam_sw ≤
          Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) := by
      have hNdeg : (N_tot : ℝ) ^ deg_poly ≤ ((N_tot : ℝ) + 1) ^ deg_poly :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
      have hpoly1 : (1 : ℝ) ≤ ((N_tot : ℝ) + 1) ^ deg_poly := one_le_pow₀ (by linarith)
      have h1le : (1 : ℝ) ≤ Real.exp (Real.sqrt (N_tot : ℝ)) * ((N_tot : ℝ) + 1) ^ deg_poly :=
        one_le_mul_of_one_le_of_one_le hexp_ge1 hpoly1
      have h2 : 2 * (8 : ℝ) ^ (2 * q) * K_sum * (N_tot : ℝ) ^ deg_poly * Real.exp (Real.sqrt (N_tot : ℝ)) ≤
          2 * (8 : ℝ) ^ (2 * q) * K_sum * ((N_tot : ℝ) + 1) ^ deg_poly * Real.exp (Real.sqrt (N_tot : ℝ)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hNdeg (by positivity : 0 ≤ 2 * (8 : ℝ) ^ (2 * q) * K_sum))
          (Real.exp_pos _).le
      calc 1 + (∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) / lam_sw
          ≤ Real.exp (Real.sqrt (N_tot : ℝ)) * ((N_tot : ℝ) + 1) ^ deg_poly +
              2 * (8 : ℝ) ^ (2 * q) * K_sum * ((N_tot : ℝ) + 1) ^ deg_poly * Real.exp (Real.sqrt (N_tot : ℝ)) := by
            linarith [h1le, hratio, h2]
        _ = Real.exp (Real.sqrt (N_tot : ℝ)) * ((2 * (8 : ℝ) ^ (2 * q) * K_sum + 1) * ((N_tot : ℝ) + 1) ^ deg_poly) := by
            ring
        _ ≤ Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_right hC_sum (by positivity)
    have hE_le_D : E n ≤ (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) * D n := by
      have hmul := mul_le_mul_of_nonneg_left htot_le hlam_pos.le
      rw [mul_add, mul_one, mul_div_cancel₀ _ hlam_pos.ne'] at hmul
      have hcomb : lam_sw * E n ≤ lam_sw * ((Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) * D n) := by
        calc lam_sw * E n
            ≤ (lam_sw + ∑ r : N.R, N.stochasticMassActionRate (N.volumeScale κ V hV) n r) * D n := hE_le_tot
          _ ≤ (lam_sw * (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly))) * D n :=
              mul_le_mul_of_nonneg_right hmul (hD_pos n).le
          _ = lam_sw * ((Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) * D n) := by ring
      exact le_of_mul_le_mul_left hcomb hlam_pos
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨⟨D, E, lam_sw, hD_pos, hE_pos, hlam_pos, hlam_lo, hlam_hi,
    hrow, hdel, hE_lo, hE_hi, hD_lo, hD_hi⟩⟩

end CRNT.Network.StationaryPermanence
