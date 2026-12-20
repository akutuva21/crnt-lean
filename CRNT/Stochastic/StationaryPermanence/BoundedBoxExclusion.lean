import CRNT.Stochastic.StationaryPermanence.BandMass
import CRNT.Stochastic.StationaryPermanence.BoundaryLift
import CRNT.Stochastic.StationaryPermanence.LocalTracking
import CRNT.Persistence.UnconditionalWRPersistence

/-!
# Exponential boundary exclusion on any fixed bounded box for all weakly reversible networks

Milestone 4 (Part 2) of `docs/stochastic-permanence-plan.md`:

For **every** finite weakly reversible mass-action chemical reaction network `N` (arbitrary
dimension, arbitrary deficiency, **no conservativity**, **no complex balance**, **no uniform
return-time hypothesis (R)**, and **no moment assumptions**), every positive rate vector `κ`,
every positive anchor family `o V / V → xstar > 0`, and every fixed concentration box bound
`B_box > 0`, there exist `ε > 0` and `a > 0` such that eventually as `V → ∞`, **every**
CME-stationary probability `p` supported on the communicating class of `o V` satisfies:

`∑' n, (if (∀ q, (n q : ℝ) ≤ B_box * V) ∧ (∃ q, (n q : ℝ) / V < ε) then p n else 0) ≤ exp (-a * V)`.

This reduces the full open research target (`GeneralGoal`) to establishing an exponential
*upper* tail `p {∃ q, n q > M * V} ≤ exp (-c * V)` (and existence of an anchored invariant law).
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Elementary bound: `δ * (1 + log (1 / δ)) ≤ δ + 2 * √δ` for `0 < δ`. -/
private theorem mul_one_add_log_inv_le' {δ : ℝ} (hδ : 0 < δ) :
    δ * (1 + Real.log (1 / δ)) ≤ δ + 2 * Real.sqrt δ := by
  have hsq_pos : 0 < Real.sqrt (1 / δ) := Real.sqrt_pos.mpr (div_pos one_pos hδ)
  have hlog : Real.log (1 / δ) = 2 * Real.log (Real.sqrt (1 / δ)) := by
    rw [Real.log_sqrt (div_nonneg zero_le_one hδ.le)]
    ring
  have hle : Real.log (Real.sqrt (1 / δ)) ≤ Real.sqrt (1 / δ) - 1 :=
    Real.log_le_sub_one_of_pos hsq_pos
  have h1 : Real.log (1 / δ) ≤ 2 * Real.sqrt (1 / δ) := by linarith
  have h2 : δ * (2 * Real.sqrt (1 / δ)) = 2 * Real.sqrt δ := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    have hsq : Real.sqrt δ * Real.sqrt δ = δ := Real.mul_self_sqrt hδ.le
    have hne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
    calc δ * (2 * (1 / Real.sqrt δ))
        = (Real.sqrt δ * Real.sqrt δ) * (2 * (1 / Real.sqrt δ)) := by rw [hsq]
      _ = 2 * Real.sqrt δ := by field_simp [hne]
  have h3 := mul_le_mul_of_nonneg_left h1 hδ.le
  linarith

/-- The boundary-layer mass of `p` inside the concentration box `{n | ∀ q, n q ≤ B_box * V}`. -/
noncomputable def boxBoundaryMass (p : (S → ℕ) → ℝ) (V B_box ε : ℝ) : ℝ := by
  classical
  exact ∑' n, if (∀ q, (n q : ℝ) ≤ B_box * V) ∧ (∃ q, (n q : ℝ) / V < ε) then p n else 0

set_option maxHeartbeats 800000 in
/-- **Unconditional bounded-box exponential boundary exclusion** for all weakly reversible
mass-action networks (nonempty species). -/
theorem bounded_box_boundary_exclusion_nonempty (N : Network S) [Nonempty S]
    (hWR : N.WeaklyReversible) (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q)))
    (B_box : ℝ) (hB_box : 0 < B_box) :
    ∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧
      ∀ᶠ V : ℝ in atTop, ∃ hV : 0 < V,
        ∀ p : (S → ℕ) → ℝ,
          (∀ n, 0 ≤ p n) →
          HasSum p 1 →
          (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
          N.IsCMEStationary (N.volumeScale κ V hV) p →
          boxBoundaryMass p V B_box ε ≤ Real.exp (-a * V) := by
  classical
  -- 1. Step A (`StrictBand`), Step B (`BandMass`), Step C (`BoundaryLift`)
  obtain ⟨B⟩ := exists_strictBand N hWR κ xstar hxstar
  obtain ⟨b_exp, hb_exp_pos, hev_band⟩ := band_mass_exp_small N κ xstar B o ho
  obtain ⟨a₀, C_step, C_cost, ha₀_pos, hC_step_pos, hC_cost_pos, hlift_all⟩ :=
    boundary_lift_exists N κ hWR xstar hxstar o ho B_box hB_box
  -- 2. Choose lift size `δ > 0`
  set η_δ : ℝ := min 1 (b_exp / (12 * C_cost)) with hη_δ_def
  have hη_δ_pos : 0 < η_δ := lt_min zero_lt_one (div_pos hb_exp_pos (by positivity))
  set δ : ℝ := min (min (a₀ / (4 * C_step)) (B.lo_in / (4 * C_step))) (η_δ ^ 2) with hδ_def
  have hδ_pos : 0 < δ := lt_min (lt_min (div_pos ha₀_pos (by positivity))
    (div_pos B.hlo_in (by positivity))) (sq_pos_of_pos hη_δ_pos)
  have hδ_a₀ : C_step * δ ≤ a₀ / 4 := by
    have h1 : δ ≤ a₀ / (4 * C_step) := le_trans (min_le_left _ _) (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hC_step_pos.le
    have heq : C_step * (a₀ / (4 * C_step)) = a₀ / 4 := by field_simp [hC_step_pos.ne']
    linarith
  have hδ_lo : C_step * δ ≤ B.lo_in / 4 := by
    have h1 : δ ≤ B.lo_in / (4 * C_step) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 hC_step_pos.le
    have heq : C_step * (B.lo_in / (4 * C_step)) = B.lo_in / 4 := by field_simp [hC_step_pos.ne']
    linarith
  have hδ_cost : C_cost * δ * (1 + Real.log (1 / δ)) ≤ b_exp / 4 := by
    have hδ_sq : δ ≤ η_δ ^ 2 := min_le_right _ _
    have hη_le1 : η_δ ≤ 1 := min_le_left _ _
    have hsqrt_le : Real.sqrt δ ≤ η_δ := by
      calc Real.sqrt δ ≤ Real.sqrt (η_δ ^ 2) := Real.sqrt_le_sqrt hδ_sq
        _ = η_δ := Real.sqrt_sq hη_δ_pos.le
    have hδ_le_η : δ ≤ η_δ := le_trans hδ_sq (by nlinarith [hη_δ_pos, hη_le1])
    have h1 : δ * (1 + Real.log (1 / δ)) ≤ 3 * η_δ := by
      have := mul_one_add_log_inv_le' hδ_pos
      linarith
    have hη_b : η_δ ≤ b_exp / (12 * C_cost) := min_le_right _ _
    have h2 : C_cost * (3 * η_δ) ≤ b_exp / 4 := by
      have := mul_le_mul_of_nonneg_left hη_b (show 0 ≤ 3 * C_cost by positivity)
      have heq : 3 * C_cost * (b_exp / (12 * C_cost)) = b_exp / 4 := by
        field_simp [hC_cost_pos.ne']; ring
      linarith
    have h3 := mul_le_mul_of_nonneg_left h1 hC_cost_pos.le
    linarith
  have hev_lift := hlift_all δ hδ_pos hδ_a₀
  -- 3. Target parameters `ε = B.lo_in / 4`, `a = b_exp / 4`
  set ε : ℝ := B.lo_in / 4 with hε_def
  set a : ℝ := b_exp / 4 with ha_def
  have hε_pos : 0 < ε := by have := B.hlo_in; positivity
  have ha_pos : 0 < a := by positivity
  refine ⟨ε, a, hε_pos, ha_pos, ?_⟩
  -- 4. Eventual volume thresholds
  set d : ℕ := Fintype.card S with hd_def
  have hev_poly : ∀ᶠ V : ℝ in atTop,
      ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d ≤ Real.exp ((b_exp / 12) * V) := by
    have hlim : Tendsto (fun V : ℝ => (B_box * V + 2) ^ d / Real.exp ((b_exp / 12) * V))
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun V : ℝ => ((b_exp / 12) * V) ^ d / Real.exp ((b_exp / 12) * V))
          atTop (𝓝 0) :=
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).comp
          (Tendsto.const_mul_atTop (by positivity : 0 < b_exp / 12) tendsto_id) |> fun h => by
            convert h using 1; funext V; simp only [Function.comp_apply, id_eq, Real.exp_neg]; ring
      have hscale : ∀ᶠ V : ℝ in atTop,
          0 ≤ (B_box * V + 2) ^ d / Real.exp ((b_exp / 12) * V) ∧
          (B_box * V + 2) ^ d / Real.exp ((b_exp / 12) * V) ≤
            ((B_box + 2) / (b_exp / 12)) ^ d *
              (((b_exp / 12) * V) ^ d / Real.exp ((b_exp / 12) * V)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with V hV1
        refine ⟨by positivity, ?_⟩
        rw [mul_div_assoc', ← mul_pow]
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ d)
          (Real.exp_pos _).le
        have hne : b_exp / 12 ≠ 0 := by positivity
        have heq : (B_box + 2) / (b_exp / 12) * (b_exp / 12 * V) = (B_box + 2) * V := by
          field_simp [hne]
        rw [heq]; nlinarith
      refine squeeze_zero' (hscale.mono fun _ h => h.1) (hscale.mono fun _ h => h.2) ?_
      simpa using h1.const_mul (((B_box + 2) / (b_exp / 12)) ^ d)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (Iic_mem_nhds zero_lt_one)]
      with V hV hle
    have hceil : ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ≤ B_box * V + 2 := by
      have hlt : (⌈B_box * V⌉₊ : ℝ) < B_box * V + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; linarith
    have hpow : ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d ≤ (B_box * V + 2) ^ d :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hceil d
    have hdiv := (div_le_one (Real.exp_pos ((b_exp / 12) * V))).mp hle
    exact hpow.trans hdiv
  have hev_const : ∀ᶠ V : ℝ in atTop,
      1 ≤ V ∧
      C_step / V ≤ B.lo_in / 4 ∧
      C_cost * (1 + Real.log (1 / δ)) ≤ (b_exp / 12) * V ∧
      2 < Real.exp ((b_exp / 3) * V) := by
    have hexp2 : ∀ᶠ V : ℝ in atTop, 2 < Real.exp ((b_exp / 3) * V) :=
      (Real.tendsto_exp_atTop.comp
        (Tendsto.const_mul_atTop (by positivity : 0 < b_exp / 3) tendsto_id)).eventually
        (eventually_gt_atTop 2)
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (4 * C_step / B.lo_in),
      eventually_ge_atTop (12 * C_cost * (1 + Real.log (1 / δ)) / b_exp),
      hexp2] with V hV1 hV2 hV3 hV4
    have hV0 : 0 < V := by linarith
    refine ⟨hV1, ?_, ?_, hV4⟩
    · rw [div_le_iff₀ hV0]
      have := mul_le_mul_of_nonneg_left hV2 (show 0 ≤ B.lo_in / 4 by have := B.hlo_in; positivity)
      have heq : B.lo_in / 4 * (4 * C_step / B.lo_in) = C_step := by field_simp [B.hlo_in.ne']
      linarith
    · have := mul_le_mul_of_nonneg_left hV3 (show 0 ≤ b_exp / 12 by positivity)
      have heq : b_exp / 12 * (12 * C_cost * (1 + Real.log (1 / δ)) / b_exp) =
          C_cost * (1 + Real.log (1 / δ)) := by field_simp [hb_exp_pos.ne']
      linarith
  have hev_all := hev_band.and (hev_lift.and (hev_poly.and hev_const))
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp hev_all
  -- 5. Proof by contradiction!
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  have hbad_seq : ∀ k : ℕ, ∃ (V : ℝ) (hV : 0 < V) (p : (S → ℕ) → ℝ),
      max V₀ ((k : ℝ) + 1) ≤ V ∧
      (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
      (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) ∧
      N.IsCMEStationary (N.volumeScale κ V hV) p ∧
      Real.exp (-a * V) < boxBoundaryMass p V B_box ε := by
    intro k
    obtain ⟨V, hVge, hfail⟩ := hnot (max V₀ ((k : ℝ) + 1))
    have hV1 : 1 ≤ V := (hV₀ V (le_trans (le_max_left _ _) hVge)).2.2.2.1
    have hV : 0 < V := by linarith
    obtain ⟨p, hp0, hpsum, hpsupp, hpcme, hgt⟩ := hfail hV
    exact ⟨V, hV, p, hVge, hp0, hpsum, hpsupp, hpcme, hgt⟩
  choose Vs hVs ps hVs_ge hps0 hps_sum hps_supp hps_cme hps_gt using hbad_seq
  have hVs_atTop : Tendsto Vs atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (le_max_right V₀ ((k : ℝ) + 1)) (hVs_ge k))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- 6. For each `k`, extract a heavy lifted count `m_k`
  have hheavy_lift : ∀ k : ℕ, ∃ m : S → ℕ,
      (N.jumpSystem (N.volumeScale κ (Vs k) (hVs k))).ReachPos (o (Vs k)) m ∧
      (∀ q, min (a₀ / 2) δ ≤ (m q : ℝ) / Vs k ∧ (m q : ℝ) / Vs k ≤ B_box + B.lo_in / 2) ∧
      4 * B.s_band < B.g (fun q => (m q : ℝ) / Vs k) ∧
      Real.exp (-(2 * b_exp / 3) * Vs k) ≤ ps k m := by
    intro k
    set V := Vs k
    have hV : 0 < V := hVs k
    set κV := N.volumeScale κ V hV
    have hprop := hV₀ V (le_trans (le_max_left _ _) (hVs_ge k))
    rcases hprop with ⟨⟨_, hband_k⟩, ⟨_, hlift_k⟩, hpoly_k, ⟨hV1, hVC, hVcost, _⟩⟩
    set K_box : ℕ := ⌈B_box * V⌉₊ + 1
    let Box : Finset (S → ℕ) := Fintype.piFinset fun _ : S => Finset.range K_box
    have hBox_card : (Box.card : ℝ) = ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d := by
      simp only [Box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
        Finset.card_univ, hd_def, Nat.cast_pow, K_box]
    let OutSet : Finset (S → ℕ) := Box.filter fun n =>
      (∀ q, (n q : ℝ) ≤ B_box * V) ∧ (∃ q : S, (n q : ℝ) / V < ε)
    have hout_eq : boxBoundaryMass (ps k) V B_box ε = ∑ n ∈ OutSet, ps k n := by
      unfold boxBoundaryMass
      rw [tsum_eq_sum (s := Box) (fun n hn => by
        split_ifs with hcond
        · exfalso; apply hn
          rw [Fintype.mem_piFinset]
          intro q
          rw [Finset.mem_range]
          have h1 : n q ≤ ⌈B_box * V⌉₊ := Nat.le_ceil _ |> fun h => by
            exact_mod_cast (hcond.1 q).trans h
          omega
        · rfl)]
      rw [Finset.sum_filter]
    have hOut_ne : OutSet.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : boxBoundaryMass (ps k) V B_box ε = 0 := by rw [hout_eq, hemp, Finset.sum_empty]
      linarith [hps_gt k, Real.exp_pos (-a * V)]
    obtain ⟨nk, hnk_mem, hnk_max⟩ := OutSet.exists_max_image (ps k) hOut_ne
    have hnk_ge : Real.exp (-a * V) / (Box.card : ℝ) ≤ ps k nk := by
      have hsum_le : ∑ n ∈ OutSet, ps k n ≤ (Box.card : ℝ) * ps k nk := by
        calc ∑ n ∈ OutSet, ps k n
            ≤ ∑ _n ∈ OutSet, ps k nk := Finset.sum_le_sum fun n hn => hnk_max n hn
          _ = (OutSet.card : ℝ) * ps k nk := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Box.card : ℝ) * ps k nk := by
              refine mul_le_mul_of_nonneg_right ?_ (hps0 k nk)
              exact_mod_cast Finset.card_filter_le _ _
      have hcard_pos : (0 : ℝ) < Box.card := by rw [hBox_card]; positivity
      rw [div_le_iff₀' hcard_pos]
      linarith [hps_gt k, hout_eq]
    have hnk_reach : (N.jumpSystem κV).ReachPos (o V) nk := by
      by_contra hnr
      have h0 : ps k nk = 0 := hps_supp k nk hnr
      have hcard_pos : (0 : ℝ) < Box.card := by rw [hBox_card]; positivity
      have hpos : 0 < Real.exp (-a * V) / (Box.card : ℝ) := div_pos (Real.exp_pos _) hcard_pos
      linarith
    have hnk_cond := (Finset.mem_filter.mp hnk_mem).2
    have hnk_box : ∀ q, (nk q : ℝ) ≤ B_box * V := hnk_cond.1
    have hnk_low : ∃ q₀ : S, (nk q₀ : ℝ) / V < ε := hnk_cond.2
    have hnk_exp : Real.exp (-(b_exp / 3) * V) ≤ ps k nk := by
      refine le_trans ?_ hnk_ge
      have hcard_pos : (0 : ℝ) < Box.card := by rw [hBox_card]; positivity
      rw [le_div_iff₀ hcard_pos, hBox_card]
      calc Real.exp (-(b_exp / 3) * V) * ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d
          ≤ Real.exp (-(b_exp / 3) * V) * Real.exp ((b_exp / 12) * V) :=
            mul_le_mul_of_nonneg_left hpoly_k (Real.exp_pos _).le
        _ = Real.exp (-a * V) := by rw [← Real.exp_add, ha_def]; congr 1; ring
    -- Apply Step C (`hlift_k`) to `nk`!
    obtain ⟨mk, hmk_reach, hmk_lo, hmk_disp, hmk_cost⟩ :=
      hlift_k (ps k) (hps0 k) (hps_cme k) nk hnk_reach hnk_box
    have hstep_sum : C_step * (δ + 1 / V) ≤ B.lo_in / 2 := by
      have : C_step * (δ + 1 / V) = C_step * δ + C_step / V := by ring
      linarith [hδ_lo, hVC]
    have hmk_hi : ∀ q, (mk q : ℝ) / V ≤ B_box + B.lo_in / 2 := fun q => by
      have h1 : (nk q : ℝ) / V ≤ B_box := (div_le_iff₀ hV).mpr (hnk_box q)
      have h2 := le_abs_self ((mk q : ℝ) / V - (nk q : ℝ) / V)
      linarith [hmk_disp q, hstep_sum]
    have hmk_out : 4 * B.s_band < B.g (fun q => (mk q : ℝ) / V) := by
      by_contra hle
      push Not at hle
      have hcomp := B.hcompact (fun q => (mk q : ℝ) / V) ((B.g_le_iff _ _).mp hle)
      obtain ⟨q₀, hq₀⟩ := hnk_low
      have hdisp := hmk_disp q₀
      have hhi_q₀ := le_abs_self ((mk q₀ : ℝ) / V - (nk q₀ : ℝ) / V)
      have hlo_q₀ := (hcomp q₀).1
      linarith [hε_def, hstep_sum]
    have hmk_mass : Real.exp (-(2 * b_exp / 3) * V) ≤ ps k mk := by
      have hexp_cost : Real.exp (C_cost * (δ * V + 1) * (1 + Real.log (1 / δ))) ≤
          Real.exp ((b_exp / 3) * V) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : C_cost * (δ * V + 1) * (1 + Real.log (1 / δ)) =
            (C_cost * δ * (1 + Real.log (1 / δ))) * V + C_cost * (1 + Real.log (1 / δ)) := by ring
        have h2 : (C_cost * δ * (1 + Real.log (1 / δ))) * V ≤ (b_exp / 4) * V :=
          mul_le_mul_of_nonneg_right hδ_cost hV.le
        linarith [hVcost]
      have h1 : Real.exp (-(b_exp / 3) * V) ≤ ps k mk * Real.exp ((b_exp / 3) * V) :=
        le_trans hnk_exp (hmk_cost.trans (mul_le_mul_of_nonneg_left hexp_cost (hps0 k mk)))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b_exp / 3) * V)).le
      have hmul_eq : ps k mk * Real.exp ((b_exp / 3) * V) * Real.exp (-(b_exp / 3) * V) =
          ps k mk := by
        rw [mul_assoc, ← Real.exp_add]; simp
      have hlhs : Real.exp (-(b_exp / 3) * V) * Real.exp (-(b_exp / 3) * V) =
          Real.exp (-(2 * b_exp / 3) * V) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    exact ⟨mk, hmk_reach, fun q => ⟨hmk_lo q, hmk_hi q⟩, hmk_out, hmk_mass⟩
  choose ms hms_reach hms_box hms_out hms_mass using hheavy_lift
  -- 7. Extract a convergent subsequence `y_{φ k} = m_{φ k} / V_{φ k} → y_lim`
  let ys : ℕ → Concentration S := fun k q => (ms k q : ℝ) / Vs k
  set lo_lift : ℝ := min (a₀ / 2) δ with hlo_lift_def
  have hlo_lift_pos : 0 < lo_lift := lt_min (by positivity) hδ_pos
  have hys_Icc : ∀ k, ys k ∈ Set.Icc (fun _ : S => lo_lift) (fun _ : S => B_box + B.lo_in / 2) :=
    fun k => ⟨fun q => (hms_box k q).1, fun q => (hms_box k q).2⟩
  obtain ⟨y_lim, hy_lim_mem, φ, hφ_mono, hφ_tendsto⟩ :=
    isCompact_Icc.tendsto_subseq hys_Icc
  have hy_lim_pos : y_lim.Positive := fun q => lt_of_lt_of_le hlo_lift_pos (hy_lim_mem.1 q)
  have ho_sub_tendsto : Tendsto (fun k => fun q => (o (Vs (φ k)) q : ℝ) / Vs (φ k))
      atTop (𝓝 xstar) := by
    rw [tendsto_pi_nhds]
    intro q
    exact (ho q).comp (hVs_atTop.comp hφ_mono.tendsto_atTop)
  have hy_lim_sub : y_lim - xstar ∈ N.stoichSubspace := by
    have hS_closed : IsClosed (N.stoichSubspace : Set (Concentration S)) :=
      N.stoichSubspace.isClosed_of_finiteDimensional
    refine hS_closed.mem_of_tendsto (hφ_tendsto.sub ho_sub_tendsto)
      (Filter.Eventually.of_forall fun k => ?_)
    exact scaled_sub_mem_stoichSubspace_of_reachPos N _ (hms_reach (φ k)) (Vs (φ k))
  have hy_lim_class : y_lim ∈ N.positiveCompatibilityClass xstar :=
    ⟨hy_lim_sub, hy_lim_pos⟩
  have hy_lim_g : 4 * B.s_band ≤ B.g y_lim :=
    ge_of_tendsto ((B.continuous_g.tendsto y_lim).comp hφ_tendsto)
      (Filter.Eventually.of_forall fun k => (hms_out (φ k)).le)
  -- 8. Follow the deterministic ODE from `y_lim` until it enters `B.K`, crossing the open band
  obtain ⟨γ, η_γ, M_γ, hη_γ, hηM_γ, hγ0, hγd, hγbox⟩ :=
    N.weaklyReversible_exists_global_confined_solution κ hWR hy_lim_pos
  obtain ⟨T, hT0, hTK⟩ := B.hK_absorb y_lim hy_lim_class γ hγ0 hγd
  have hγ_cont : ContinuousOn γ (Set.Icc 0 T) := fun t ht =>
    (hγd t ht.1).continuousAt.continuousWithinAt
  have hgγ_cont : ContinuousOn (fun t => B.g (γ t)) (Set.Icc 0 T) :=
    B.continuous_g.comp_continuousOn hγ_cont
  have hgγ0 : (9 / 4) * B.s_band ≤ B.g (γ 0) := by
    rw [hγ0]; linarith [hy_lim_g, B.hs_band]
  have hgγT : B.g (γ T) ≤ (9 / 4) * B.s_band := by
    have hK0 : B.g (γ T) ≤ 0 := (B.g_le_iff _ _).mpr (B.hK_inside (γ T) (hTK T le_rfl))
    linarith [B.hs_band]
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ :=
    intermediate_value_Icc' hT0 hgγ_cont ⟨hgγT, hgγ0⟩
  have hopen_band : IsOpen {z : Concentration S |
      2 * B.s_band < B.g z ∧ B.g z < (5 / 2) * B.s_band} :=
    (isOpen_lt continuous_const B.continuous_g).inter (isOpen_lt B.continuous_g continuous_const)
  have hmem_open : γ t_star ∈ {z : Concentration S |
      2 * B.s_band < B.g z ∧ B.g z < (5 / 2) * B.s_band} := by
    simp only [Set.mem_ofPred_eq, ht_star_eq]
    constructor <;> linarith [B.hs_band]
  obtain ⟨r_euc, hr_euc_pos, hr_ball⟩ :=
    Metric.isOpen_iff.mp hopen_band (γ t_star) hmem_open
  have hsq_in_band : ∀ z : Concentration S,
      ∑ q : S, (z q - γ t_star q) ^ 2 < r_euc ^ 2 →
      2 * B.s_band ≤ B.g z ∧ B.g z ≤ (5 / 2) * B.s_band := by
    intro z hz
    have hdist : dist z (γ t_star) < r_euc := by
      rw [dist_pi_lt_iff hr_euc_pos]
      intro q
      rw [Real.dist_eq]
      have hq_sq : (z q - γ t_star q) ^ 2 < r_euc ^ 2 :=
        lt_of_le_of_lt (Finset.single_le_sum (f := fun q' => (z q' - γ t_star q') ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ q)) hz
      have habs : |z q - γ t_star q| < |r_euc| := sq_lt_sq.mp hq_sq
      rwa [abs_of_pos hr_euc_pos] at habs
    have hmem := hr_ball hdist
    exact ⟨hmem.1.le, hmem.2.le⟩
  -- 9. Apply `uniformized_local_tracking` along `γ` on `[0, t_star]`!
  obtain ⟨δ_init, V_track, hδ_init_pos, _, htrack⟩ :=
    uniformized_local_tracking N κ (T := t_star) (R_box := max 1 M_γ) (r_ball := r_euc)
      ht_star_mem.1 (le_max_left _ _) hr_euc_pos γ
      (fun t ht => hγd t ht.1)
      (fun t ht q => ⟨le_trans hη_γ.le (hγbox t ht.1 q).1,
        le_trans (hγbox t ht.1 q).2 (le_max_right _ _)⟩)
  -- Pick `k` large enough that `ys (φ k)` is within `δ_init` of `γ 0 = y_lim` and `Vs (φ k) ≥ V_track`
  have hinit_zero : Tendsto (fun k => ∑ q : S, (ys (φ k) q - γ 0 q) ^ 2) atTop (𝓝 0) := by
    rw [hγ0]
    have h1 : Tendsto (fun k => ∑ q : S, (ys (φ k) q - y_lim q) ^ 2) atTop
        (𝓝 (∑ q : S, (y_lim q - y_lim q) ^ 2)) :=
      tendsto_finsetSum _ fun q _ =>
        (((tendsto_pi_nhds.mp hφ_tendsto) q).sub tendsto_const_nhds).pow 2
    simpa using h1
  have hev_k : ∀ᶠ k : ℕ in atTop,
      ∑ q : S, (ys (φ k) q - γ 0 q) ^ 2 ≤ δ_init ^ 2 ∧ V_track ≤ Vs (φ k) :=
    (hinit_zero.eventually (Iic_mem_nhds (sq_pos_of_pos hδ_init_pos))).and
      ((hVs_atTop.comp hφ_mono.tendsto_atTop).eventually (eventually_ge_atTop V_track))
  obtain ⟨k, hk_init, hk_V⟩ := hev_k.exists
  -- 10. Contradiction with Step B (`hband_j`) at `j = φ k`!
  set j := φ k
  set V := Vs j
  have hV : 0 < V := hVs j
  set κV := N.volumeScale κ V hV
  have hprop := hV₀ V (le_trans (le_max_left _ _) (hVs_ge j))
  rcases hprop with ⟨⟨_, hband_j⟩, _, _, ⟨_, _, _, hVexp2⟩⟩
  have htrack_j := htrack V hV hk_V (ps j) (hps0 j) (hps_sum j) (hps_cme j) (ms j) hk_init
  have hball_le_band :
      (∑' m, if ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 < r_euc ^ 2 then ps j m else 0) ≤
      (∑' m, if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
          B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0) := by
    have hs1 : Summable fun m =>
        if ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 < r_euc ^ 2 then ps j m else 0 :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> linarith [hps0 j m])
        (fun m => by split_ifs <;> linarith [hps0 j m]) (hps_sum j).summable
    have hs2 : Summable fun m =>
        if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
            B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0 :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> linarith [hps0 j m])
        (fun m => by split_ifs <;> linarith [hps0 j m]) (hps_sum j).summable
    refine hs1.tsum_le_tsum (fun m => ?_) hs2
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (hsq_in_band (fun q => (m q : ℝ) / V) h1) h2
    · exact hps0 j m
    · exact le_rfl
  have hband_upper := hband_j (ps j) (hps0 j) (hps_sum j) (hps_supp j) (hps_cme j)
  have hband_lower : Real.exp (-(2 * b_exp / 3) * V) / 2 ≤ Real.exp (-b_exp * V) :=
    le_trans (div_le_div_of_nonneg_right (hms_mass j) (by norm_num))
      (htrack_j.trans (hball_le_band.trans hband_upper))
  have hcontra : Real.exp (-b_exp * V) < Real.exp (-(2 * b_exp / 3) * V) / 2 := by
    have hmul := mul_lt_mul_of_pos_right hVexp2 (Real.exp_pos (-b_exp * V))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (b_exp / 3) * V + -b_exp * V = -(2 * b_exp / 3) * V := by ring
    rw [hexp_eq] at hmul
    linarith
  linarith

/-- **Unconditional bounded-box exponential boundary exclusion** for all finite weakly reversible
mass-action networks (arbitrary species type, no conservativity or moment assumptions). -/
theorem bounded_box_boundary_exclusion (N : Network S) (hWR : N.WeaklyReversible)
    (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q)))
    (B_box : ℝ) (hB_box : 0 < B_box) :
    ∃ ε a : ℝ, 0 < ε ∧ 0 < a ∧
      ∀ᶠ V : ℝ in atTop, ∃ hV : 0 < V,
        ∀ p : (S → ℕ) → ℝ,
          (∀ n, 0 ≤ p n) →
          HasSum p 1 →
          (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
          N.IsCMEStationary (N.volumeScale κ V hV) p →
          boxBoundaryMass p V B_box ε ≤ Real.exp (-a * V) := by
  by_cases hne : Nonempty S
  · exact bounded_box_boundary_exclusion_nonempty N hWR κ o xstar hxstar ho B_box hB_box
  · have : IsEmpty S := not_nonempty_iff.mp hne
    refine ⟨1, 1, zero_lt_one, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    refine ⟨hV, fun p _ _ _ _ => ?_⟩
    have h0 : boxBoundaryMass p V B_box 1 = 0 := by
      unfold boxBoundaryMass; simp
    rw [h0]; exact (Real.exp_pos _).le

end CRNT.Network.StationaryPermanence
