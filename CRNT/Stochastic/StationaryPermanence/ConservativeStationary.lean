import CRNT.Stochastic.StationaryPermanence.BandMass
import CRNT.Stochastic.StationaryPermanence.BoundaryLift
import CRNT.Persistence.UnconditionalWRPersistence

/-!
# Exponential stationary permanence for all conservative weakly reversible networks

Step D of `docs/stochastic-permanence-plan.md`, completing the standalone milestone
`ConservativeGoal`:

For **every** finite conservative weakly reversible mass-action chemical reaction network `N`
(arbitrary species dimension, arbitrary linkage-class count, arbitrary deficiency, **without**
any complex-balance or deficiency-zero hypothesis), every positive rate vector `κ`, and every
anchor family `o V / V → xstar > 0`:

1. For every `V > 0`, the communicating class of `o V` admits an invariant probability law
   (`exists_invariantOn_of_conservative`).
2. There exist `0 < lo ≤ hi` and `c > 0` such that eventually as `V → ∞`, **every** invariant
   probability law `p` on the communicating class of `o V` satisfies
   `outsideMass p V lo hi ≤ exp (-c * V)`.

The proof combines:
* Step A (`StrictBand.exists_strictBand`): strict inward-drift band `g(x) = max_i (b_i - a_i · x)`
  around the classwise absorbing compact set `K ⊆ positiveCompatibilityClass xstar`;
* Step B (`BandMass.band_mass_exp_small`): exponentially small stationary mass `≤ exp (-b_exp * V)`
  on the band `{2 * s_band ≤ g ≤ (5/2) * s_band}`;
* Step C (`BoundaryLift.boundary_lift_exists`): Dickson uniform-length lifting from the boundary
  layer to the interior with sub-exponentially tunable cost `exp (C_cost * (δ V + 1) * (1 + log (1/δ)))`;
* Step D (this file): pigeonhole + boundary lift + compactness subsequence + ODE crossing of the
  open band `(2 * s_band, (5/2) * s_band)` + `conservative_lln` Chebyshev concentration +
  invariance contradiction.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Elementary bound: `log (1 / δ) ≤ 2 / √δ` for `0 < δ`, hence
`δ * (1 + log (1 / δ)) ≤ δ + 2 * √δ`. -/
private theorem mul_one_add_log_inv_le {δ : ℝ} (hδ : 0 < δ) :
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

/-- Continuity of `gronwallBound` at `(0, 0)` for fixed `K ≥ 0`, `t ≥ 0`. -/
private theorem tendsto_gronwallBound_zero {K t : ℝ} (_hK : 0 ≤ K) (_ht : 0 ≤ t)
    {δs εs : ℕ → ℝ} (hδ : Tendsto δs atTop (𝓝 0)) (hε : Tendsto εs atTop (𝓝 0)) :
    Tendsto (fun k => gronwallBound (δs k) K (εs k) t) atTop (𝓝 0) := by
  by_cases hK0 : K = 0
  · subst hK0
    have hfun : (fun k => gronwallBound (δs k) 0 (εs k) t) = fun k => δs k + εs k * t := by
      funext k; simp [gronwallBound]
    rw [hfun]
    simpa using hδ.add (hε.mul_const t)
  · have hfun : (fun k => gronwallBound (δs k) K (εs k) t) =
        fun k => δs k * Real.exp (K * t) + (εs k / K) * (Real.exp (K * t) - 1) := by
      funext k; simp [gronwallBound, hK0]
    rw [hfun]
    simpa using (hδ.mul_const (Real.exp (K * t))).add
      ((hε.div_const K).mul_const (Real.exp (K * t) - 1))

/-- Row sum of `N.transition` over `reachClass` equals `1` for conservative networks. -/
private theorem sum_transition_reachClass_eq_one (N : Network S) (κ : N.RateConstants)
    (hcons : N.IsConservative) {t : ℝ} (ht : 0 ≤ t) (n : S → ℕ) :
    ∑ m ∈ N.reachClass κ hcons n, N.transition κ t n m = 1 := by
  have hclosed : (N.jumpSystem κ).ClosedOn (N.reachClass κ hcons n) := fun a ha r hr =>
    (N.mem_reachClass κ hcons).mpr (((N.mem_reachClass κ hcons).mp ha).tail ⟨r, hr, rfl⟩)
  have hn_mem : n ∈ N.reachClass κ hcons n :=
    (N.mem_reachClass κ hcons).mpr Relation.ReflTransGen.refl
  exact (N.jumpSystem κ).sum_Pmin_closedOn hclosed ht hn_mem

set_option maxHeartbeats 800000 in
/-- **Exponential stationary permanence for conservative weakly reversible networks**
when the species type is nonempty. -/
theorem target_of_conservative_nonempty (N : Network S) [Nonempty S]
    (hWR : N.WeaklyReversible) (hcons : N.IsConservative) (κ : N.RateConstants) :
    Target N κ := by
  classical
  intro o xstar hxstar ho
  -- 1. Extract positive P-invariant `w` and box bound `B_box` on `reachClass (o V)`
  rcases hcons with ⟨w, hwinv, hwpos⟩
  have hcons : N.IsConservative := ⟨w, hwinv, hwpos⟩
  set M_w : ℝ := 1 + ∑ q : S, w q * xstar q with hM_w_def
  have hM_w_pos : 0 < M_w := by
    have : 0 ≤ ∑ q : S, w q * xstar q :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hwpos q).le (hxstar q).le
    linarith
  set B_box : ℝ := max 1 (∑ q : S, M_w / w q) with hB_box_def
  have hB_box_pos : 0 < B_box := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hev_Mw : ∀ᶠ V : ℝ in atTop, 0 < V ∧ ∑ q : S, w q * (o V q : ℝ) ≤ M_w * V := by
    have hlim : Tendsto (fun V : ℝ => ∑ q : S, w q * ((o V q : ℝ) / V)) atTop
        (𝓝 (∑ q : S, w q * xstar q)) :=
      tendsto_finsetSum _ fun q _ => (ho q).const_mul (w q)
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hlim.eventually (Iic_mem_nhds (show ∑ q : S, w q * xstar q < M_w by linarith))] with V hV hle
    refine ⟨hV, ?_⟩
    have hmul := mul_le_mul_of_nonneg_right hle hV.le
    have hsum_eq : (∑ q : S, w q * ((o V q : ℝ) / V)) * V = ∑ q : S, w q * (o V q : ℝ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by field_simp [hV.ne']
    linarith
  have hreach_box : ∀ (V : ℝ) (hV : 0 < V), ∑ q : S, w q * (o V q : ℝ) ≤ M_w * V →
      ∀ n : S → ℕ, (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n →
        ∑ q : S, w q * (n q : ℝ) ≤ M_w * V ∧ ∀ q : S, (n q : ℝ) ≤ B_box * V := by
    intro V hV hMo n hreach
    have hweq := N.weight_of_reachPos (N.volumeScale κ V hV) hwinv hreach
    refine ⟨by linarith, fun q => ?_⟩
    have hq1 : w q * (n q : ℝ) ≤ M_w * V := by
      have hsingle : w q * (n q : ℝ) ≤ ∑ q' : S, w q' * (n q' : ℝ) :=
        Finset.single_le_sum (f := fun q' => w q' * (n q' : ℝ))
          (fun q' _ => mul_nonneg (hwpos q').le (Nat.cast_nonneg _)) (Finset.mem_univ q)
      linarith
    have hq2 : (n q : ℝ) ≤ (M_w / w q) * V := by
      have := (le_div_iff₀ (hwpos q)).mpr (by linarith : (n q : ℝ) * w q ≤ M_w * V)
      linarith [show M_w * V / w q = (M_w / w q) * V by ring]
    have hq3 : M_w / w q ≤ B_box := le_trans
      (Finset.single_le_sum (f := fun q' => M_w / w q')
        (fun q' _ => div_nonneg hM_w_pos.le (hwpos q').le) (Finset.mem_univ q))
      (le_max_right _ _)
    exact le_trans hq2 (mul_le_mul_of_nonneg_right hq3 hV.le)
  -- 2. Step A (`StrictBand`), Step B (`BandMass`), Step C (`BoundaryLift`)
  obtain ⟨B⟩ := exists_strictBand N hWR κ xstar hxstar
  obtain ⟨b_exp, hb_exp_pos, hev_band⟩ := band_mass_exp_small N κ xstar B o ho
  obtain ⟨a₀, C_step, C_cost, ha₀_pos, hC_step_pos, hC_cost_pos, hlift_all⟩ :=
    boundary_lift_exists N κ hWR xstar hxstar o ho B_box hB_box_pos
  -- 3. Choose lift size `δ > 0`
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
      have := mul_one_add_log_inv_le hδ_pos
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
  -- 4. Target parameters `lo, hi, c`
  set lo : ℝ := B.lo_in / 4 with hlo_def
  set hi : ℝ := max B_box B.lo_in with hhi_def
  set c : ℝ := b_exp / 4 with hc_def
  have hlo_pos : 0 < lo := by have := B.hlo_in; positivity
  have hlo_hi : lo ≤ hi := le_trans (by linarith [B.hlo_in]) (le_max_right _ _)
  have hc_pos : 0 < c := by positivity
  refine ⟨lo, hi, c, hlo_pos, hlo_hi, hc_pos, ?_⟩
  -- 5. Existence of `InvariantOn` holds for all `V > 0`; prove the tail bound by contradiction!
  suffices htail : ∀ᶠ V : ℝ in atTop, ∃ hV : 0 < V,
      ∀ p, InvariantOn N (N.volumeScale κ V hV) (o V) p →
        outsideMass p V lo hi ≤ Real.exp (-c * V) by
    filter_upwards [htail] with V ⟨hV, hbound⟩
    exact ⟨hV, exists_invariantOn_of_conservative N (N.volumeScale κ V hV) hWR hcons (o V), hbound⟩
  -- Collect polynomial-vs-exponential eventual thresholds on `V`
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
    have hlog_nn : 0 ≤ 1 + Real.log (1 / δ) := by
      have h1 : 1 ≤ 1 / δ := by
        rw [one_le_div hδ_pos]
        have : δ ≤ 1 := le_trans (min_le_right _ _) (by
          have h1 := min_le_left (1 : ℝ) (b_exp / (12 * C_cost))
          nlinarith [hη_δ_pos])
        exact this
      linarith [Real.log_nonneg h1]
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
  have hev_all : ∀ᶠ V : ℝ in atTop,
      (0 < V ∧ ∑ q : S, w q * (o V q : ℝ) ≤ M_w * V) ∧
      (∃ hV : 0 < V, ∀ p : (S → ℕ) → ℝ, (∀ n, 0 ≤ p n) → HasSum p 1 →
        (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
        N.IsCMEStationary (N.volumeScale κ V hV) p →
        (∑' n, if 2 * B.s_band ≤ B.g (fun q => (n q : ℝ) / V) ∧
            B.g (fun q => (n q : ℝ) / V) ≤ (5 / 2) * B.s_band then p n else 0) ≤
          Real.exp (-b_exp * V)) ∧
      (∃ hV : 0 < V, ∀ p : (S → ℕ) → ℝ, (∀ n, 0 ≤ p n) →
        N.IsCMEStationary (N.volumeScale κ V hV) p →
        ∀ n : S → ℕ, (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n →
          (∀ q, (n q : ℝ) ≤ B_box * V) →
          ∃ m : S → ℕ,
            (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) m ∧
            (∀ q, min (a₀ / 2) δ ≤ (m q : ℝ) / V) ∧
            (∀ q, |(m q : ℝ) / V - (n q : ℝ) / V| ≤ C_step * (δ + 1 / V)) ∧
            p n ≤ p m * Real.exp (C_cost * (δ * V + 1) * (1 + Real.log (1 / δ)))) ∧
      ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d ≤ Real.exp ((b_exp / 12) * V) ∧
      (1 ≤ V ∧ C_step / V ≤ B.lo_in / 4 ∧
        C_cost * (1 + Real.log (1 / δ)) ≤ (b_exp / 12) * V ∧
        2 < Real.exp ((b_exp / 3) * V)) :=
    hev_Mw.and (hev_band.and (hev_lift.and (hev_poly.and hev_const)))
  obtain ⟨V₀, hV₀⟩ := eventually_atTop.mp hev_all
  -- Proof by contradiction!
  by_contra hnot
  rw [Filter.eventually_atTop] at hnot
  push Not at hnot
  -- Extract a sequence `V_k ≥ max V₀ (k + 1)` violating the tail bound
  have hbad_seq : ∀ k : ℕ, ∃ (V : ℝ) (hV : 0 < V) (p : (S → ℕ) → ℝ),
      max V₀ ((k : ℝ) + 1) ≤ V ∧
      InvariantOn N (N.volumeScale κ V hV) (o V) p ∧
      Real.exp (-c * V) < outsideMass p V lo hi := by
    intro k
    obtain ⟨V, hVge, hfail⟩ := hnot (max V₀ ((k : ℝ) + 1))
    have hV : 0 < V := (hV₀ V (le_trans (le_max_left _ _) hVge)).1.1
    obtain ⟨p, hp, hgt⟩ := hfail hV
    exact ⟨V, hV, p, hVge, hp, hgt⟩
  choose Vs hVs ps hVs_ge hps hps_gt using hbad_seq
  have hVs_atTop : Tendsto Vs atTop atTop :=
    tendsto_atTop_mono (fun k => le_trans (le_max_right V₀ ((k : ℝ) + 1)) (hVs_ge k))
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- For each `k`, find a heavy lifted state `m_k`!
  have hheavy_lift : ∀ k : ℕ, ∃ m : S → ℕ,
      (N.jumpSystem (N.volumeScale κ (Vs k) (hVs k))).ReachPos (o (Vs k)) m ∧
      (∀ q, min (a₀ / 2) δ ≤ (m q : ℝ) / Vs k ∧ (m q : ℝ) / Vs k ≤ B_box) ∧
      4 * B.s_band < B.g (fun q => (m q : ℝ) / Vs k) ∧
      Real.exp (-(2 * b_exp / 3) * Vs k) ≤ ps k m := by
    intro k
    set V := Vs k
    have hV : 0 < V := hVs k
    set κV := N.volumeScale κ V hV
    have hprop := hV₀ V (le_trans (le_max_left _ _) (hVs_ge k))
    rcases hprop with ⟨⟨_, hMo⟩, ⟨_, hband_k⟩, ⟨_, hlift_k⟩, hpoly_k, ⟨hV1, hVC, hVcost, _⟩⟩
    have hpcme : N.IsCMEStationary κV (ps k) :=
      isCMEStationary_of_invariantOn_of_conservative N κV hcons (hps k)
    rcases hps k with ⟨hp0, _, hpsupp, _⟩
    -- Pigeonhole on the finite box `Box_k = {n | ∀ q, n q ≤ ⌈B_box * V⌉₊}`
    set K_box : ℕ := ⌈B_box * V⌉₊ + 1
    let Box : Finset (S → ℕ) := Fintype.piFinset fun _ : S => Finset.range K_box
    have hBox_card : (Box.card : ℝ) = ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d := by
      simp only [Box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const,
        Finset.card_univ, hd_def, Nat.cast_pow, K_box]
    have hsupp_Box : ∀ n : S → ℕ, n ∉ Box → ps k n = 0 := by
      intro n hn
      by_contra hne
      have hreach : (N.jumpSystem κV).ReachPos (o V) n := by
        by_contra hnr; exact hne (hpsupp n hnr)
      have hnb := (hreach_box V hV hMo n hreach).2
      apply hn
      rw [Fintype.mem_piFinset]
      intro q
      rw [Finset.mem_range]
      have h1 : n q ≤ ⌈B_box * V⌉₊ := Nat.le_ceil _ |> fun h => by exact_mod_cast (hnb q).trans h
      omega
    -- Rewrite `outsideMass` as a finite sum over `Box`
    let OutSet : Finset (S → ℕ) := Box.filter fun n =>
      ∃ q : S, (n q : ℝ) / V < lo ∨ hi < (n q : ℝ) / V
    have hout_eq : outsideMass (ps k) V lo hi = ∑ n ∈ OutSet, ps k n := by
      unfold outsideMass
      rw [tsum_eq_sum (s := Box) (fun n hn => by split_ifs <;> simp [hsupp_Box n hn])]
      rw [Finset.sum_filter]
    have hOut_ne : OutSet.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have h0 : outsideMass (ps k) V lo hi = 0 := by rw [hout_eq, hemp, Finset.sum_empty]
      linarith [hps_gt k, Real.exp_pos (-c * V)]
    -- Pick `n_k ∈ OutSet` maximizing `ps k n`
    obtain ⟨nk, hnk_mem, hnk_max⟩ := OutSet.exists_max_image (ps k) hOut_ne
    have hnk_ge : Real.exp (-c * V) / (Box.card : ℝ) ≤ ps k nk := by
      have hsum_le : ∑ n ∈ OutSet, ps k n ≤ (Box.card : ℝ) * ps k nk := by
        calc ∑ n ∈ OutSet, ps k n
            ≤ ∑ _n ∈ OutSet, ps k nk := Finset.sum_le_sum fun n hn => hnk_max n hn
          _ = (OutSet.card : ℝ) * ps k nk := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (Box.card : ℝ) * ps k nk := by
              refine mul_le_mul_of_nonneg_right ?_ (hp0 nk)
              exact_mod_cast Finset.card_filter_le _ _
      have hcard_pos : (0 : ℝ) < Box.card := by
        rw [hBox_card]; positivity
      rw [div_le_iff₀' hcard_pos]
      linarith [hps_gt k, hout_eq]
    have hnk_reach : (N.jumpSystem κV).ReachPos (o V) nk := by
      by_contra hnr
      have h0 : ps k nk = 0 := hpsupp nk hnr
      have hcard_pos : (0 : ℝ) < Box.card := by rw [hBox_card]; positivity
      have hpos : 0 < Real.exp (-c * V) / (Box.card : ℝ) := div_pos (Real.exp_pos _) hcard_pos
      linarith
    have hnk_box : ∀ q, (nk q : ℝ) ≤ B_box * V := (hreach_box V hV hMo nk hnk_reach).2
    have hnk_low : ∃ q₀ : S, (nk q₀ : ℝ) / V < lo := by
      obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp hnk_mem).2
      rcases hq₀ with hlt | hgt
      · exact ⟨q₀, hlt⟩
      · exfalso
        have hle_B : (nk q₀ : ℝ) / V ≤ B_box := (div_le_iff₀ hV).mpr (hnk_box q₀)
        have hB_le_hi : B_box ≤ hi := le_max_left _ _
        linarith
    have hnk_exp : Real.exp (-(b_exp / 3) * V) ≤ ps k nk := by
      refine le_trans ?_ hnk_ge
      have hcard_pos : (0 : ℝ) < Box.card := by rw [hBox_card]; positivity
      rw [le_div_iff₀ hcard_pos, hBox_card]
      calc Real.exp (-(b_exp / 3) * V) * ((⌈B_box * V⌉₊ + 1 : ℕ) : ℝ) ^ d
          ≤ Real.exp (-(b_exp / 3) * V) * Real.exp ((b_exp / 12) * V) :=
            mul_le_mul_of_nonneg_left hpoly_k (Real.exp_pos _).le
        _ = Real.exp (-c * V) := by
            rw [← Real.exp_add, hc_def]; congr 1; ring
    -- Apply Step C (`hlift_k`) to `nk`!
    obtain ⟨mk, hmk_reach, hmk_lo, hmk_disp, hmk_cost⟩ := hlift_k (ps k) hp0 hpcme nk hnk_reach hnk_box
    have hmk_hi : ∀ q, (mk q : ℝ) / V ≤ B_box := fun q =>
      (div_le_iff₀ hV).mpr ((hreach_box V hV hMo mk hmk_reach).2 q)
    have hmk_out : 4 * B.s_band < B.g (fun q => (mk q : ℝ) / V) := by
      by_contra hle
      push Not at hle
      have hcomp := B.hcompact (fun q => (mk q : ℝ) / V) ((B.g_le_iff _ _).mp hle)
      obtain ⟨q₀, hq₀⟩ := hnk_low
      have hdisp := hmk_disp q₀
      have hhi_q₀ := le_abs_self ((mk q₀ : ℝ) / V - (nk q₀ : ℝ) / V)
      have hlo_q₀ := (hcomp q₀).1
      have hstep_sum : C_step * (δ + 1 / V) ≤ B.lo_in / 2 := by
        have : C_step * (δ + 1 / V) = C_step * δ + C_step / V := by ring
        linarith [hδ_lo, hVC]
      linarith [hlo_def]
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
        le_trans hnk_exp (hmk_cost.trans (mul_le_mul_of_nonneg_left hexp_cost (hp0 mk)))
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(b_exp / 3) * V)).le
      have hmul_eq : ps k mk * Real.exp ((b_exp / 3) * V) * Real.exp (-(b_exp / 3) * V) =
          ps k mk := by
        rw [mul_assoc, ← Real.exp_add]
        simp
      have hlhs : Real.exp (-(b_exp / 3) * V) * Real.exp (-(b_exp / 3) * V) =
          Real.exp (-(2 * b_exp / 3) * V) := by
        rw [← Real.exp_add]; congr 1; ring
      linarith
    exact ⟨mk, hmk_reach, fun q => ⟨hmk_lo q, hmk_hi q⟩, hmk_out, hmk_mass⟩
  choose ms hms_reach hms_box hms_out hms_mass using hheavy_lift
  -- 6. Extract a convergent subsequence `y_{φ k} = m_{φ k} / V_{φ k} → y_lim`
  let ys : ℕ → Concentration S := fun k q => (ms k q : ℝ) / Vs k
  set lo_lift : ℝ := min (a₀ / 2) δ with hlo_lift_def
  have hlo_lift_pos : 0 < lo_lift := lt_min (by positivity) hδ_pos
  have hys_Icc : ∀ k, ys k ∈ Set.Icc (fun _ : S => lo_lift) (fun _ : S => B_box) := fun k =>
    ⟨fun q => (hms_box k q).1, fun q => (hms_box k q).2⟩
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
  -- 7. Follow the deterministic ODE from `y_lim` until it enters `B.K`, crossing the open band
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
  -- Open Euclidean ball around `γ t_star` contained in `{2 * s_band ≤ g ≤ (5/2) * s_band}`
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
  -- 8. Apply `conservative_lln` along `γ` on `[0, T]`
  obtain ⟨C₁, C₂, hC₁, hC₂, hlln⟩ :=
    N.conservative_lln κ hwinv hwpos hM_w_pos.le γ hγ_cont
      (fun t ht => hγd t ht.1.le)
      (fun t ht => ⟨fun q => le_trans hη_γ.le (hγbox t ht.1 q).1, fun q => (hγbox t ht.1 q).2⟩)
  -- As `k → ∞`, `gronwallBound (∑ q, (ys (φ k) q - y_lim q)^2) C₁ (C₂ / Vs (φ k)) t_star → 0`
  have hinit_zero : Tendsto (fun k => ∑ q : S, (ys (φ k) q - y_lim q) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ∑ q : S, (ys (φ k) q - y_lim q) ^ 2) atTop
        (𝓝 (∑ q : S, (y_lim q - y_lim q) ^ 2)) :=
      tendsto_finsetSum _ fun q _ =>
        (((tendsto_pi_nhds.mp hφ_tendsto) q).sub tendsto_const_nhds).pow 2
    simpa using h1
  have hnoise_zero : Tendsto (fun k => C₂ / Vs (φ k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (hVs_atTop.comp hφ_mono.tendsto_atTop)
  have hgb_zero := tendsto_gronwallBound_zero hC₁ ht_star_mem.1 hinit_zero hnoise_zero
  obtain ⟨k, hk_gb⟩ := (hgb_zero.eventually
    (Iic_mem_nhds (show (0 : ℝ) < r_euc ^ 2 / 2 by positivity))).exists
  -- 9. Chebyshev + invariance contradiction at index `j = φ k`!
  set j := φ k
  set V := Vs j
  have hV : 0 < V := hVs j
  set κV := N.volumeScale κ V hV
  have hprop := hV₀ V (le_trans (le_max_left _ _) (hVs_ge j))
  rcases hprop with ⟨⟨_, hMo⟩, ⟨_, hband_j⟩, _, _, ⟨hV1, _, _, hVexp2⟩⟩
  have hpcme : N.IsCMEStationary κV (ps j) :=
    isCMEStationary_of_invariantOn_of_conservative N κV hcons (hps j)
  rcases hps j with ⟨hp0, hpsum, hpsupp, hpinv⟩
  have hmj_w : ∑ q : S, w q * (ms j q : ℝ) ≤ M_w * V :=
    (hreach_box V hV hMo (ms j) (hms_reach j)).1
  have hlln_j := hlln V hV1 (ms j) hmj_w t_star ht_star_mem
  rw [hγ0] at hlln_j
  have hexp_err : ∑' m, N.transition κV t_star (ms j) m *
      ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 ≤ r_euc ^ 2 / 2 :=
    hlln_j.trans hk_gb
  -- Finite support `K_cls = reachClass κV hcons (ms j)`
  set K_cls := N.reachClass κV hcons (ms j)
  have htrans_supp : ∀ m ∉ K_cls, N.transition κV t_star (ms j) m = 0 := fun m hm =>
    N.transition_eq_zero_of_not_reachPos κV t_star fun hr =>
      hm ((N.mem_reachClass κV hcons).mpr hr)
  have htrans_nn : ∀ m, 0 ≤ N.transition κV t_star (ms j) m := fun m =>
    (N.jumpSystem κV).Pmin_nonneg t_star ht_star_mem.1 (ms j) m
  have htrans_sum1 : ∑ m ∈ K_cls, N.transition κV t_star (ms j) m = 1 :=
    sum_transition_reachClass_eq_one N κV hcons ht_star_mem.1 (ms j)
  -- Chebyshev: transition probability into the band is at least `1 / 2`
  let BandK : Finset (S → ℕ) := K_cls.filter fun m =>
    2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
    B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band
  let BadK : Finset (S → ℕ) := K_cls.filter fun m =>
    ¬ (2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
       B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band)
  have hBad_le : ∑ m ∈ BadK, N.transition κV t_star (ms j) m ≤ 1 / 2 := by
    have h1 : r_euc ^ 2 * ∑ m ∈ BadK, N.transition κV t_star (ms j) m ≤
        ∑ m ∈ K_cls, N.transition κV t_star (ms j) m *
          ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ BadK, r_euc ^ 2 * N.transition κV t_star (ms j) m
          ≤ ∑ m ∈ BadK, N.transition κV t_star (ms j) m *
              ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hnotb := (Finset.mem_filter.mp hm).2
            have hsq_ge : r_euc ^ 2 ≤ ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 := by
              by_contra hlt; push Not at hlt
              exact hnotb (hsq_in_band (fun q => (m q : ℝ) / V) hlt)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hsq_ge (htrans_nn m)
        _ ≤ ∑ m ∈ K_cls, N.transition κV t_star (ms j) m *
              ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ => ?_
            exact mul_nonneg (htrans_nn m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have htsum_eq : ∑' m, N.transition κV t_star (ms j) m *
        ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 =
        ∑ m ∈ K_cls, N.transition κV t_star (ms j) m *
          ∑ q : S, ((m q : ℝ) / V - γ t_star q) ^ 2 :=
      tsum_eq_sum fun m hm => by rw [htrans_supp m hm, zero_mul]
    rw [← htsum_eq] at h1
    have h2 : r_euc ^ 2 * ∑ m ∈ BadK, N.transition κV t_star (ms j) m ≤ r_euc ^ 2 / 2 :=
      h1.trans hexp_err
    have hr2_pos : 0 < r_euc ^ 2 := sq_pos_of_pos hr_euc_pos
    nlinarith
  have hBand_ge : 1 / 2 ≤ ∑ m ∈ BandK, N.transition κV t_star (ms j) m := by
    have hsplit : ∑ m ∈ BandK, N.transition κV t_star (ms j) m +
        ∑ m ∈ BadK, N.transition κV t_star (ms j) m = 1 := by
      rw [← htrans_sum1]
      exact Finset.sum_filter_add_sum_filter_not K_cls _ _
    linarith
  -- Invariance: `ps j m ≥ ps j (ms j) * N.transition κV t_star (ms j) m` for every `m`
  have hinv_le : ∀ m : S → ℕ, ps j (ms j) * N.transition κV t_star (ms j) m ≤ ps j m := by
    intro m
    rw [← hpinv t_star ht_star_mem.1 m]
    have hsumm : Summable fun n => ps j n * N.transition κV t_star n m := by
      refine summable_of_ne_finset_zero (s := N.reachClass κV hcons (o V)) fun n hn => ?_
      have h0 : ps j n = 0 := hpsupp n fun hr => hn ((N.mem_reachClass κV hcons).mpr hr)
      rw [h0, zero_mul]
    exact hsumm.le_tsum (ms j) fun n _ =>
      mul_nonneg (hp0 n) ((N.jumpSystem κV).Pmin_nonneg t_star ht_star_mem.1 n m)
  -- Lower bound on band mass of `ps j`
  have hband_lower : Real.exp (-(2 * b_exp / 3) * V) / 2 ≤
      ∑' m, if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
          B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0 := by
    have hs_band : Summable fun m =>
        if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
            B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0 :=
      Summable.of_nonneg_of_le (fun m => by split_ifs <;> linarith [hp0 m])
        (fun m => by split_ifs <;> linarith [hp0 m]) hpsum.summable
    have hsum_le_tsum : ∑ m ∈ BandK, ps j m ≤
        ∑' m, if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
            B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0 := by
      have heq : ∑ m ∈ BandK, ps j m = ∑ m ∈ BandK,
          if 2 * B.s_band ≤ B.g (fun q => (m q : ℝ) / V) ∧
              B.g (fun q => (m q : ℝ) / V) ≤ (5 / 2) * B.s_band then ps j m else 0 :=
        Finset.sum_congr rfl fun m hm => by simp [(Finset.mem_filter.mp hm).2]
      rw [heq]
      exact hs_band.sum_le_tsum BandK fun m _ => by split_ifs <;> linarith [hp0 m]
    calc Real.exp (-(2 * b_exp / 3) * V) / 2
        = Real.exp (-(2 * b_exp / 3) * V) * (1 / 2) := by ring
      _ ≤ ps j (ms j) * ∑ m ∈ BandK, N.transition κV t_star (ms j) m :=
          mul_le_mul (hms_mass j) hBand_ge (by norm_num) (hp0 (ms j))
      _ = ∑ m ∈ BandK, ps j (ms j) * N.transition κV t_star (ms j) m := by rw [Finset.mul_sum]
      _ ≤ ∑ m ∈ BandK, ps j m := Finset.sum_le_sum fun m _ => hinv_le m
      _ ≤ _ := hsum_le_tsum
  -- Upper bound on band mass of `ps j` from Step B!
  have hband_upper := hband_j (ps j) hp0 hpsum hpsupp hpcme
  -- Contradiction: `exp (-(2 * b_exp / 3) * V) / 2 > exp (-b_exp * V)` since `exp ((b_exp / 3) * V) > 2`
  have hcontra : Real.exp (-b_exp * V) < Real.exp (-(2 * b_exp / 3) * V) / 2 := by
    have hmul := mul_lt_mul_of_pos_right hVexp2 (Real.exp_pos (-b_exp * V))
    rw [← Real.exp_add] at hmul
    have hexp_eq : (b_exp / 3) * V + -b_exp * V = -(2 * b_exp / 3) * V := by ring
    rw [hexp_eq] at hmul
    linarith
  linarith

/-- **Main theorem (`ConservativeGoal`)**: every finite conservative weakly reversible
mass-action network satisfies large-volume exponential stationary permanence. -/
theorem conservative_stationary_permanence : ConservativeGoal := by
  intro Species _ _ N hWR hcons κ
  by_cases hne : Nonempty Species
  · exact target_of_conservative_nonempty N hWR hcons κ
  · have : IsEmpty Species := not_nonempty_iff.mp hne
    intro o _ _ _
    refine ⟨1, 1, 1, zero_lt_one, le_rfl, zero_lt_one, ?_⟩
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with V hV
    refine ⟨hV, exists_invariantOn_of_conservative N (N.volumeScale κ V hV) hWR hcons (o V),
      fun p _ => ?_⟩
    have h0 : outsideMass p V 1 1 = 0 := by
      unfold outsideMass
      simp
    rw [h0]
    exact (Real.exp_pos _).le

end CRNT.Network.StationaryPermanence
