import CRNT.Stochastic.StationaryPermanence.StrictBand

/-!
# Exponentially small stationary mass in the strict-drift band

Step B of `docs/stochastic-permanence-plan.md`, proved for **all** weakly reversible mass-action
networks (no conservativity or moment assumption on `p`).

Given `B : StrictBandData N κ xstar` and an anchor family `o V / V → xstar`, we build the smooth
exponential-sum Lyapunov test
`W_V(n) = ∑ i, exp (θ * V * (B.b i - ∑ q, B.a i q * (n q / V)))`,
capped at `L_cap = exp (3 * θ * V * B.s_band)`. Since `min W_V L_cap - L_cap` has finite support,
the CME stationarity identity applies without any moment assumption on `p`, yielding
`∃ b_exp > 0` such that eventually as `V → ∞`, for every CME-stationary probability `p` supported
on the communicating class of `o V`,
`∑' n, (if 2 * B.s_band ≤ B.g (n / V) ≤ (5/2) * B.s_band then p n else 0) ≤ exp (-b_exp * V)`.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Quadratic upper bound for `exp u - 1` on `|u| ≤ 1`. -/
private theorem exp_sub_one_le_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u - 1 ≤ u + u ^ 2 := by
  have hb := Real.exp_bound hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one, Nat.factorial_two] at hb
  have h1 : Real.exp u - (1 + u) ≤ |u| ^ 2 * ((2 + 1 : ℝ) / (2 * 2)) := by
    have hle := le_abs_self (Real.exp u - (1 + u))
    linarith [hb]
  have h2 : |u| ^ 2 = u ^ 2 := sq_abs u
  rw [h2] at h1
  nlinarith [sq_nonneg u]

/-- Coarse upper bound for `exp u - 1` on `|u| ≤ 1`. -/
private theorem exp_sub_one_le_two_abs {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u - 1 ≤ 2 * |u| := by
  have h1 := exp_sub_one_le_add_sq hu
  have h2 : u ≤ |u| := le_abs_self u
  have h3 : u ^ 2 ≤ |u| := by
    rw [← sq_abs]
    nlinarith [abs_nonneg u]
  linarith

/-- Dot product of `B.a i` with `F_κ(x)` expanded over reactions. -/
private theorem dot_massActionVectorField_eq_sum (N : Network S) (κ : N.RateConstants)
    (a : S → ℝ) (x : Concentration S) :
    ∑ q, a q * N.massActionVectorField κ x q =
      ∑ r : N.R, N.massActionRate κ r x * ∑ q, a q * N.reactionVector r q := by
  simp only [massActionVectorField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  exact Finset.sum_congr rfl fun q _ => by ring

/-- Exact generator of a single exponential summand `W_i(n) = exp (θ * V * (b_i - a_i · (n / V)))`. -/
private theorem observableGenerator_exp_summand (N : Network S) (κ : N.RateConstants)
    {V : ℝ} (hV : 0 < V) (θ : ℝ) (a : S → ℝ) (b : ℝ) (n : S → ℕ) :
    let W : (S → ℕ) → ℝ := fun m => Real.exp (θ * V * (b - ∑ q, a q * ((m q : ℝ) / V)))
    N.observableGenerator (N.volumeScale κ V hV) W n =
      V * W n * ∑ r : N.R,
        N.densRate κ V r n * (Real.exp (-θ * ∑ q, a q * N.reactionVector r q) - 1) := by
  intro W
  unfold observableGenerator
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases hen : N.Enabled n r
  · rw [N.stochasticRate_volumeScale κ hV n r]
    have hfire : N.fireCount n r = N.jumpNextCount n r := by
      funext q
      rw [N.fireCount_of_enabled hen]
      rfl
    have hdiff : θ * V * (b - ∑ q, a q * ((N.fireCount n r q : ℝ) / V)) =
        θ * V * (b - ∑ q, a q * ((n q : ℝ) / V)) +
          (-θ * ∑ q, a q * N.reactionVector r q) := by
      rw [hfire]
      have hsub : (∑ q, a q * ((N.jumpNextCount n r q : ℝ) / V)) -
          (∑ q, a q * ((n q : ℝ) / V)) =
          (∑ q, a q * N.reactionVector r q) / V := by
        rw [← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun q _ => ?_
        have h1 := congrFun (jumpNextCount_cast_sub_eq N hen) q
        rw [← h1]
        field_simp [hV.ne']
      have hsub' : V * ((∑ q, a q * ((N.jumpNextCount n r q : ℝ) / V)) -
          (∑ q, a q * ((n q : ℝ) / V))) = ∑ q, a q * N.reactionVector r q := by
        rw [hsub]; field_simp [hV.ne']
      calc θ * V * (b - ∑ q, a q * ((N.jumpNextCount n r q : ℝ) / V))
          = θ * V * (b - ∑ q, a q * ((n q : ℝ) / V)) -
              θ * (V * ((∑ q, a q * ((N.jumpNextCount n r q : ℝ) / V)) -
                (∑ q, a q * ((n q : ℝ) / V)))) := by ring
        _ = θ * V * (b - ∑ q, a q * ((n q : ℝ) / V)) +
              (-θ * ∑ q, a q * N.reactionVector r q) := by rw [hsub']; ring
    have hWfire : W (N.fireCount n r) =
        W n * Real.exp (-θ * ∑ q, a q * N.reactionVector r q) := by
      change Real.exp (θ * V * (b - ∑ q, a q * ((N.fireCount n r q : ℝ) / V))) =
        Real.exp (θ * V * (b - ∑ q, a q * ((n q : ℝ) / V))) *
          Real.exp (-θ * ∑ q, a q * N.reactionVector r q)
      rw [hdiff, Real.exp_add]
    rw [hWfire]
    ring
  · have h0 : N.stochasticMassActionRate (N.volumeScale κ V hV) n r = 0 :=
      N.stochasticMassActionRate_eq_zero_of_not_enabled _ n r hen
    have h0' : N.densRate κ V r n = 0 := by
      have h1 := N.stochasticRate_volumeScale κ hV n r
      rw [h0] at h1
      exact (mul_eq_zero.mp h1.symm).resolve_left hV.ne'
    rw [h0, h0']
    ring

/-- Capping a test function at `L` decreases the generator at unsaturated states. -/
private theorem observableGenerator_min_le_of_lt (N : Network S) (κ : N.RateConstants)
    (W : (S → ℕ) → ℝ) (L : ℝ) {n : S → ℕ} (hW : W n ≤ L) :
    N.observableGenerator κ (fun m => min (W m) L) n ≤ N.observableGenerator κ W n := by
  unfold observableGenerator
  refine Finset.sum_le_sum fun r _ => ?_
  dsimp only
  rw [min_eq_left hW]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (min_le_left _ _) _)
    (N.stochasticMassActionRate_nonneg κ n r)

/-- Capping a test function at `L` makes the generator nonpositive at saturated states. -/
private theorem observableGenerator_min_nonpos_of_ge (N : Network S) (κ : N.RateConstants)
    (W : (S → ℕ) → ℝ) (L : ℝ) {n : S → ℕ} (hW : L ≤ W n) :
    N.observableGenerator κ (fun m => min (W m) L) n ≤ 0 := by
  unfold observableGenerator
  refine Finset.sum_nonpos fun r _ => ?_
  dsimp only
  rw [min_eq_right hW]
  exact mul_nonpos_of_nonneg_of_nonpos (N.stochasticMassActionRate_nonneg κ n r)
    (sub_nonpos.mpr (min_le_right _ _))

/-- Linearity of `observableGenerator` over finite sums. -/
private theorem observableGenerator_finset_sum {ι : Type} [Fintype ι]
    (N : Network S) (κ : N.RateConstants) (W : ι → (S → ℕ) → ℝ) (n : S → ℕ) :
    N.observableGenerator κ (fun m => ∑ i, W i m) n =
      ∑ i, N.observableGenerator κ (W i) n := by
  unfold observableGenerator
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- **Step B (Exponentially small band mass).**
For any weakly reversible network `N`, strict band `B : StrictBandData N κ xstar`, and anchor
family `o V / V → xstar`, there exists `b_exp > 0` such that eventually as `V → ∞`, every
CME-stationary probability `p` supported on the communicating class of `o V` assigns mass at most
`exp (-b_exp * V)` to the band `{n | 2 * B.s_band ≤ B.g (n / V) ≤ (5/2) * B.s_band}`. -/
theorem band_mass_exp_small (N : Network S) (κ : N.RateConstants)
    (xstar : Concentration S) (B : StrictBandData N κ xstar)
    (o : ℝ → S → ℕ) (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q))) :
    ∃ b_exp : ℝ, 0 < b_exp ∧
      ∀ᶠ V : ℝ in atTop, ∃ hV : 0 < V,
        ∀ p : (S → ℕ) → ℝ,
          (∀ n, 0 ≤ p n) →
          HasSum p 1 →
          (∀ n, ¬ (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n → p n = 0) →
          N.IsCMEStationary (N.volumeScale κ V hV) p →
          (∑' n, if 2 * B.s_band ≤ B.g (fun q => (n q : ℝ) / V) ∧
              B.g (fun q => (n q : ℝ) / V) ≤ (5 / 2) * B.s_band then p n else 0) ≤
            Real.exp (-b_exp * V) := by
  classical
  -- Uniform geometric and rate constants on `{x ≤ B.hi_in}`
  let d : B.ι → N.R → ℝ := fun i r => ∑ q, B.a i q * N.reactionVector r q
  set D_max : ℝ := 1 + ∑ i : B.ι, ∑ r : N.R, |d i r| with hD_max_def
  have hD_max_pos : 0 < D_max := by
    have : 0 ≤ ∑ i : B.ι, ∑ r : N.R, |d i r| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun r _ => abs_nonneg _
    linarith
  have hd_le_D : ∀ i r, |d i r| ≤ D_max := fun i r => by
    have h1 : |d i r| ≤ ∑ r' : N.R, |d i r'| :=
      Finset.single_le_sum (f := fun r' => |d i r'|) (fun r' _ => abs_nonneg _) (Finset.mem_univ r)
    have h2 : ∑ r' : N.R, |d i r'| ≤ ∑ i' : B.ι, ∑ r' : N.R, |d i' r'| :=
      Finset.single_le_sum (f := fun i' => ∑ r' : N.R, |d i' r'|)
        (fun i' _ => Finset.sum_nonneg fun r' _ => abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hhi_nonneg : 0 ≤ B.hi_in := le_trans B.hlo_in.le B.hlo_hi
  -- Uniform upper bound on `densRate` and `|densRate - massActionRate|` for `c / V ≤ B.hi_in`
  let R_rate : N.R → ℝ := fun r =>
    κ.k r * ((B.hi_in + N.srcMol r + 1) ^ N.srcMol r) ^ Fintype.card S
  let R_err : N.R → ℝ := fun r =>
    κ.k r * (((B.hi_in + N.srcMol r + 1) ^ N.srcMol r) ^ (Fintype.card S + 1) *
      (Fintype.card S * (N.srcMol r : ℝ) ^ 2))
  set C_rate : ℝ := ∑ r : N.R, R_rate r with hC_rate_def
  set C_err : ℝ := ∑ r : N.R, R_err r * D_max with hC_err_def
  have hC_rate_nn : 0 ≤ C_rate :=
    Finset.sum_nonneg fun r _ => mul_nonneg (κ.positive r).le (by positivity)
  have hC_err_nn : 0 ≤ C_err :=
    Finset.sum_nonneg fun r _ => mul_nonneg (mul_nonneg (κ.positive r).le (by positivity))
      hD_max_pos.le
  set C_quad : ℝ := C_rate * D_max ^ 2 with hC_quad_def
  have hC_quad_nn : 0 ≤ C_quad := mul_nonneg hC_rate_nn (sq_nonneg _)
  -- Choose fixed `θ > 0` small enough that `θ * D_max ≤ 1` and `θ * C_quad ≤ B.μ / 4`
  set θ : ℝ := min (1 / D_max) (B.μ / (4 * (C_quad + 1))) with hθ_def
  have hθ_pos : 0 < θ := lt_min (by positivity) (div_pos B.hμ (by linarith))
  have hθ_D : θ * D_max ≤ 1 := by
    have h1 : θ ≤ 1 / D_max := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hD_max_pos.le
    rwa [div_mul_cancel₀ _ hD_max_pos.ne'] at h2
  have hθ_quad : θ * C_quad ≤ B.μ / 4 := by
    have h1 : θ ≤ B.μ / (4 * (C_quad + 1)) := min_le_right _ _
    have h2 : θ * (C_quad + 1) ≤ B.μ / 4 := by
      have := mul_le_mul_of_nonneg_right h1 (show 0 ≤ C_quad + 1 by linarith)
      have hne : (C_quad + 1 : ℝ) ≠ 0 := by linarith
      calc θ * (C_quad + 1) ≤ B.μ / (4 * (C_quad + 1)) * (C_quad + 1) := this
        _ = B.μ / 4 := by field_simp [hne]
    nlinarith
  -- Constants for the band exponent
  set C_nonmax : ℝ := 2 * θ * D_max * C_rate with hC_nonmax_def
  have hC_nonmax_nn : 0 ≤ C_nonmax := by positivity
  set C_pos : ℝ := (Fintype.card B.ι : ℝ) * C_nonmax with hC_pos_def
  have hC_pos_nn : 0 ≤ C_pos := mul_nonneg (Nat.cast_nonneg _) hC_nonmax_nn
  have hsb_pos : 0 < B.s_band := B.hs_band
  have hμ_pos : 0 < B.μ := B.hμ
  set b_exp : ℝ := θ * B.s_band / 2 with hb_exp_def
  have hb_exp_pos : 0 < b_exp := by positivity
  refine ⟨b_exp, hb_exp_pos, ?_⟩
  -- Assemble the `∀ᶠ V in atTop` conditions
  have hev_anchor : ∀ᶠ V : ℝ in atTop, ∀ q : S, |(o V q : ℝ) / V - xstar q| ≤ B.δ_class := by
    have hq : ∀ q : S, ∀ᶠ V : ℝ in atTop, |(o V q : ℝ) / V - xstar q| ≤ B.δ_class := fun q => by
      have h1 := Metric.tendsto_atTop.mp (ho q) B.δ_class B.hδ_class
      filter_upwards [eventually_ge_atTop h1.choose] with V hV
      exact le_of_lt (by simpa [Real.dist_eq] using h1.choose_spec V hV)
    exact Filter.eventually_all.mpr hq
  have hev_err : ∀ᶠ V : ℝ in atTop, C_err / V ≤ B.μ / 4 := by
    have hlim : Tendsto (fun V : ℝ => C_err / V) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    exact hlim.eventually (Iic_mem_nhds (by linarith [B.hμ]))
  have hev_nonmax : ∀ᶠ V : ℝ in atTop,
      (Fintype.card B.ι : ℝ) * C_nonmax * Real.exp (-θ * B.η_gap * V) ≤ θ * B.μ / 4 := by
    have hlim : Tendsto (fun V : ℝ => (Fintype.card B.ι : ℝ) * C_nonmax *
        Real.exp (-θ * B.η_gap * V)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun V : ℝ => Real.exp (-θ * B.η_gap * V)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hneg : -θ * B.η_gap < 0 := by nlinarith [hθ_pos, B.hη_gap]
        exact Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      simpa using hexp.const_mul ((Fintype.card B.ι : ℝ) * C_nonmax)
    exact hlim.eventually (Iic_mem_nhds (by positivity))
  have hev_unsat : ∀ᶠ V : ℝ in atTop,
      (Fintype.card B.ι : ℝ) * Real.exp (-(θ * B.s_band / 2) * V) < 1 := by
    have hlim : Tendsto (fun V : ℝ => (Fintype.card B.ι : ℝ) *
        Real.exp (-(θ * B.s_band / 2) * V)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun V : ℝ => Real.exp (-(θ * B.s_band / 2) * V)) atTop (𝓝 0) := by
        refine Real.tendsto_exp_atBot.comp ?_
        have hneg : -(θ * B.s_band / 2) < 0 := by nlinarith [hθ_pos, B.hs_band]
        exact Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      simpa using hexp.const_mul (Fintype.card B.ι : ℝ)
    exact hlim.eventually (Iio_mem_nhds zero_lt_one)
  have hev_ratio : ∀ᶠ V : ℝ in atTop,
      C_pos ≤ (θ * B.μ / 4) * Real.exp (b_exp * V) := by
    have hlim : Tendsto (fun V : ℝ => (θ * B.μ / 4) * Real.exp (b_exp * V)) atTop atTop := by
      refine Tendsto.const_mul_atTop (by positivity) ?_
      exact Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hb_exp_pos tendsto_id)
    exact hlim.eventually (eventually_ge_atTop C_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ), hev_anchor, hev_err, hev_nonmax, hev_unsat,
    hev_ratio] with V hV1 hanchor herr hnonmax hunsat hratio
  have hV : 0 < V := by linarith
  refine ⟨hV, fun p hp0 hpsum hpsupp hpcme => ?_⟩
  set κV := N.volumeScale κ V hV with hκV_def
  let xV : (S → ℕ) → Concentration S := fun n q => (n q : ℝ) / V
  let Wi : B.ι → (S → ℕ) → ℝ := fun i n =>
    Real.exp (θ * V * (B.b i - ∑ q, B.a i q * xV n q))
  let W : (S → ℕ) → ℝ := fun n => ∑ i : B.ι, Wi i n
  set L_cap : ℝ := Real.exp (3 * θ * V * B.s_band) with hL_cap_def
  let f : (S → ℕ) → ℝ := fun n => min (W n) L_cap
  -- 1. `{n | f n ≠ L_cap}` is finite
  have hfin : {n : S → ℕ | f n ≠ L_cap}.Finite := by
    set K_box : ℕ := ⌈B.hi_in * V⌉₊ + 1
    refine (Fintype.piFinset fun _ : S => Finset.range K_box).finite_toSet.subset fun n hn => ?_
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    have hWlt : W n < L_cap := by
      by_contra hge
      push Not at hge
      exact hn (min_eq_right hge)
    have hgle : ∀ i : B.ι, B.b i - ∑ q, B.a i q * xV n q ≤ 4 * B.s_band := fun i => by
      have hWi_lt : Wi i n < L_cap := lt_of_le_of_lt
        (Finset.single_le_sum (f := fun j => Wi j n) (fun j _ => (Real.exp_pos _).le)
          (Finset.mem_univ i)) hWlt
      have harg := Real.exp_lt_exp.mp hWi_lt
      have hθV : 0 < θ * V := mul_pos hθ_pos hV
      have hle3 : B.b i - ∑ q, B.a i q * xV n q < 3 * B.s_band := by nlinarith
      linarith [B.hs_band]
    have hhi := B.hcompact (xV n) hgle
    intro q
    rw [Finset.mem_range]
    have hq1 : (n q : ℝ) ≤ B.hi_in * V := (div_le_iff₀ hV).mp (hhi q).2
    have hq2 : n q ≤ ⌈B.hi_in * V⌉₊ := Nat.le_ceil _ |> fun h => by exact_mod_cast hq1.trans h
    omega
  -- 2. Coarse per-summand generator bound on `{g ≤ 4 * s_band}`
  have hgen_coarse : ∀ n : S → ℕ, B.g (xV n) ≤ 4 * B.s_band → ∀ i : B.ι,
      N.observableGenerator κV (Wi i) n ≤ C_nonmax * V * Wi i n := by
    intro n hgn i
    have hbox := B.hcompact (xV n) ((B.g_le_iff (xV n) _).mp hgn)
    have hc : ∀ q, (n q : ℝ) ≤ B.hi_in * V := fun q => (div_le_iff₀ hV).mp (hbox q).2
    rw [observableGenerator_exp_summand N κ hV θ (B.a i) (B.b i) n]
    have hsum_le : ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1) ≤ C_nonmax := by
      calc ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1)
          ≤ ∑ r : N.R, R_rate r * (2 * θ * D_max) := by
            refine Finset.sum_le_sum fun r _ => ?_
            have hr_nn : 0 ≤ N.densRate κ V r n := N.densRate_nonneg κ hV r n
            have hr_le : N.densRate κ V r n ≤ R_rate r :=
              N.densRate_le κ r hV1 hhi_nonneg n hc
            have hu : |-θ * d i r| ≤ 1 := by
              rw [abs_mul, abs_neg, abs_of_pos hθ_pos]
              exact le_trans (mul_le_mul_of_nonneg_left (hd_le_D i r) hθ_pos.le) hθ_D
            have hexp : Real.exp (-θ * d i r) - 1 ≤ 2 * θ * D_max := by
              have h1 := exp_sub_one_le_two_abs hu
              rw [abs_mul, abs_neg, abs_of_pos hθ_pos] at h1
              have h2 := mul_le_mul_of_nonneg_left (hd_le_D i r) (by positivity : (0 : ℝ) ≤ 2 * θ)
              linarith
            by_cases hneg : Real.exp (-θ * d i r) - 1 ≤ 0
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos hr_nn hneg)
                (mul_nonneg (mul_nonneg (κ.positive r).le (by positivity)) (by positivity))
            · push Not at hneg
              exact mul_le_mul hr_le hexp hneg.le
                (mul_nonneg (κ.positive r).le (by positivity))
        _ = C_nonmax := by
            rw [← Finset.sum_mul, ← hC_rate_def, hC_nonmax_def]; ring
    have hVW : 0 ≤ V * Wi i n := mul_nonneg hV.le (Real.exp_pos _).le
    calc V * Wi i n * ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1)
        ≤ V * Wi i n * C_nonmax := mul_le_mul_of_nonneg_left hsum_le hVW
      _ = C_nonmax * V * Wi i n := by ring
  -- 3. Negative per-summand generator bound for near-maximizers on the band
  have hgen_near : ∀ n : S → ℕ, (N.jumpSystem κV).ReachPos (o V) n →
      B.s_band ≤ B.g (xV n) → B.g (xV n) ≤ 3 * B.s_band →
      ∀ i : B.ι, B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q →
      N.observableGenerator κV (Wi i) n ≤ -(θ * B.μ / 2) * V * Wi i n := by
    intro n hreach hglo hghi i hnear
    have hbox := B.hcompact (xV n) ((B.g_le_iff (xV n) _).mp (by linarith [B.hs_band]))
    have hc : ∀ q, (n q : ℝ) ≤ B.hi_in * V := fun q => (div_le_iff₀ hV).mp (hbox q).2
    have hsub : xV n - xV (o V) ∈ N.stoichSubspace :=
      scaled_sub_mem_stoichSubspace_of_reachPos N κV hreach V
    obtain ⟨i₀, hi₀⟩ := B.exists_eq_g (xV n)
    have hF_pos : B.μ ≤ ∑ r : N.R, N.massActionRate κ r (xV n) * d i r := by
      rw [← dot_massActionVectorField_eq_sum]
      exact B.hdrift (xV n) (xV (o V)) hanchor hsub
        ⟨i₀, by linarith⟩ ((B.g_le_iff (xV n) _).mp hghi) i
        (fun j => by linarith [B.le_g (xV n) j])
    rw [observableGenerator_exp_summand N κ hV θ (B.a i) (B.b i) n]
    have hsum_le : ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1) ≤
        -(θ * B.μ / 2) := by
      have h1 : ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1) ≤
          ∑ r : N.R, N.densRate κ V r n * (-θ * d i r + (-θ * d i r) ^ 2) := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left ?_ (N.densRate_nonneg κ hV r n)
        refine exp_sub_one_le_add_sq ?_
        rw [abs_mul, abs_neg, abs_of_pos hθ_pos]
        exact le_trans (mul_le_mul_of_nonneg_left (hd_le_D i r) hθ_pos.le) hθ_D
      have hsplit : ∑ r : N.R, N.densRate κ V r n * (-θ * d i r + (-θ * d i r) ^ 2) =
          -θ * (∑ r : N.R, N.densRate κ V r n * d i r) +
          θ ^ 2 * (∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      have hlin : B.μ - C_err / V ≤ ∑ r : N.R, N.densRate κ V r n * d i r := by
        have hdiff : |(∑ r : N.R, N.densRate κ V r n * d i r) -
            (∑ r : N.R, N.massActionRate κ r (xV n) * d i r)| ≤ C_err / V := by
          rw [← Finset.sum_sub_distrib, hC_err_def, Finset.sum_div]
          calc |∑ r : N.R, (N.densRate κ V r n * d i r - N.massActionRate κ r (xV n) * d i r)|
              ≤ ∑ r : N.R, |N.densRate κ V r n * d i r - N.massActionRate κ r (xV n) * d i r| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ r : N.R, R_err r * D_max / V := by
                refine Finset.sum_le_sum fun r _ => ?_
                have hfac : N.densRate κ V r n * d i r - N.massActionRate κ r (xV n) * d i r =
                    (N.densRate κ V r n - N.massActionRate κ r (xV n)) * d i r := by ring
                rw [hfac, abs_mul]
                have hrate := N.abs_densRate_sub κ r hV1 hhi_nonneg n hc
                calc |N.densRate κ V r n - N.massActionRate κ r (xV n)| * |d i r|
                    ≤ (R_err r / V) * D_max :=
                      mul_le_mul hrate (hd_le_D i r) (abs_nonneg _)
                        (div_nonneg (mul_nonneg (κ.positive r).le (by positivity)) hV.le)
                  _ = R_err r * D_max / V := by ring
        have hneg_le := neg_abs_le ((∑ r : N.R, N.densRate κ V r n * d i r) -
            (∑ r : N.R, N.massActionRate κ r (xV n) * d i r))
        linarith
      have hquad : ∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2 ≤ C_quad := by
        calc ∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2
            ≤ ∑ r : N.R, R_rate r * D_max ^ 2 := by
              refine Finset.sum_le_sum fun r _ => ?_
              have hsq : (d i r) ^ 2 ≤ D_max ^ 2 := by
                rw [← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hd_le_D i r) 2
              exact mul_le_mul (N.densRate_le κ r hV1 hhi_nonneg n hc) hsq
                (sq_nonneg _) (mul_nonneg (κ.positive r).le (by positivity))
          _ = C_quad := by rw [← Finset.sum_mul, ← hC_rate_def, hC_quad_def]
      have hlin' : -θ * (∑ r : N.R, N.densRate κ V r n * d i r) ≤ -θ * (B.μ - C_err / V) := by
        have := mul_le_mul_of_nonneg_left hlin hθ_pos.le
        linarith
      have hquad' : θ ^ 2 * (∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2) ≤ θ * (B.μ / 4) := by
        have hq1 : θ ^ 2 * (∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2) ≤ θ ^ 2 * C_quad :=
          mul_le_mul_of_nonneg_left hquad (sq_nonneg θ)
        have hq2 : θ ^ 2 * C_quad = θ * (θ * C_quad) := by ring
        have hq3 : θ * (θ * C_quad) ≤ θ * (B.μ / 4) := mul_le_mul_of_nonneg_left hθ_quad hθ_pos.le
        linarith
      have herr' : θ * (C_err / V) ≤ θ * (B.μ / 4) := mul_le_mul_of_nonneg_left herr hθ_pos.le
      calc ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1)
          ≤ ∑ r : N.R, N.densRate κ V r n * (-θ * d i r + (-θ * d i r) ^ 2) := h1
        _ = -θ * (∑ r : N.R, N.densRate κ V r n * d i r) +
              θ ^ 2 * (∑ r : N.R, N.densRate κ V r n * (d i r) ^ 2) := hsplit
        _ ≤ -θ * (B.μ - C_err / V) + θ * (B.μ / 4) := add_le_add hlin' hquad'
        _ = -θ * B.μ + θ * (C_err / V) + θ * (B.μ / 4) := by ring
        _ ≤ -θ * B.μ + θ * (B.μ / 4) + θ * (B.μ / 4) := by linarith
        _ = -(θ * B.μ / 2) := by ring
    have hVW : 0 ≤ V * Wi i n := mul_nonneg hV.le (Real.exp_pos _).le
    calc V * Wi i n * ∑ r : N.R, N.densRate κ V r n * (Real.exp (-θ * d i r) - 1)
        ≤ V * Wi i n * (-(θ * B.μ / 2)) := mul_le_mul_of_nonneg_left hsum_le hVW
      _ = -(θ * B.μ / 2) * V * Wi i n := by ring
  -- 4. Pointwise bound on `L f n` on the support of `p`
  set c_neg : ℝ := (θ * B.μ / 4) * V * Real.exp (2 * θ * V * B.s_band) with hc_neg_def
  set c_pos : ℝ := C_pos * V * Real.exp (θ * V * B.s_band) with hc_pos_def
  have hc_neg_pos : 0 < c_neg := by positivity
  have hc_pos_nn : 0 ≤ c_pos := by positivity
  let bandInd : (S → ℕ) → ℝ := fun n =>
    if 2 * B.s_band ≤ B.g (xV n) ∧ B.g (xV n) ≤ (5 / 2) * B.s_band then 1 else 0
  have hpointwise : ∀ n : S → ℕ,
      p n * N.observableGenerator κV f n + c_neg * (p n * bandInd n) ≤ p n * c_pos := by
    intro n
    by_cases hreach : (N.jumpSystem κV).ReachPos (o V) n
    · -- Split on `W n ≥ L_cap` vs `W n < L_cap`
      by_cases hsat : L_cap ≤ W n
      · -- Saturated: `L f n ≤ 0`, and `n` cannot be in the target band
        have hL0 : N.observableGenerator κV f n ≤ 0 :=
          observableGenerator_min_nonpos_of_ge N κV W L_cap hsat
        have hnotband : bandInd n = 0 := by
          dsimp [bandInd]
          split_ifs with hband
          · exfalso
            have hWle : W n ≤ (Fintype.card B.ι : ℝ) * Real.exp ((5 / 2) * θ * V * B.s_band) := by
              calc W n = ∑ i : B.ι, Wi i n := rfl
                _ ≤ ∑ _i : B.ι, Real.exp ((5 / 2) * θ * V * B.s_band) := by
                    refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr ?_
                    have hi := le_trans (B.le_g (xV n) i) hband.2
                    have hmul := mul_le_mul_of_nonneg_left hi (mul_nonneg hθ_pos.le hV.le)
                    linarith only [hmul]
                _ = (Fintype.card B.ι : ℝ) * Real.exp ((5 / 2) * θ * V * B.s_band) := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hlt : (Fintype.card B.ι : ℝ) * Real.exp ((5 / 2) * θ * V * B.s_band) < L_cap := by
              have hmul := mul_lt_mul_of_pos_right hunsat (Real.exp_pos (3 * θ * V * B.s_band))
              rw [one_mul, mul_assoc, ← Real.exp_add] at hmul
              have hexp_eq : -(θ * B.s_band / 2) * V + 3 * θ * V * B.s_band =
                  (5 / 2) * θ * V * B.s_band := by ring
              rwa [hexp_eq] at hmul
            linarith only [hsat, hWle, hlt]
          · rfl
        rw [hnotband, mul_zero, mul_zero, add_zero]
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (hp0 n) hL0) (mul_nonneg (hp0 n) hc_pos_nn)
      · push Not at hsat
        have hLle : N.observableGenerator κV f n ≤ ∑ i : B.ι, N.observableGenerator κV (Wi i) n := by
          rw [← observableGenerator_finset_sum]
          exact observableGenerator_min_le_of_lt N κV W L_cap hsat.le
        have hg_lt3 : B.g (xV n) < 3 * B.s_band := by
          obtain ⟨i_max, hi_max⟩ := B.exists_eq_g (xV n)
          have hWi : Wi i_max n < L_cap := lt_of_le_of_lt
            (Finset.single_le_sum (f := fun j => Wi j n) (fun j _ => (Real.exp_pos _).le)
              (Finset.mem_univ i_max)) hsat
          have harg := Real.exp_lt_exp.mp hWi
          rw [hi_max] at harg
          have hθV : 0 < θ * V := mul_pos hθ_pos hV
          have harg' : θ * V * B.g (xV n) < θ * V * (3 * B.s_band) := by
            have : 3 * θ * V * B.s_band = θ * V * (3 * B.s_band) := by ring
            linarith only [harg, this]
          exact lt_of_mul_lt_mul_left harg' hθV.le
        by_cases hglow : B.g (xV n) < B.s_band
        · -- Below the band: `bandInd n = 0` and `L f n ≤ c_pos`
          have hnotband : bandInd n = 0 := by
            dsimp [bandInd]
            split_ifs with hband
            · linarith [B.hs_band]
            · rfl
          have hW_pos : ∑ i : B.ι, N.observableGenerator κV (Wi i) n ≤ c_pos := by
            calc ∑ i : B.ι, N.observableGenerator κV (Wi i) n
                ≤ ∑ i : B.ι, C_nonmax * V * Wi i n :=
                  Finset.sum_le_sum fun i _ => hgen_coarse n (by linarith [B.hs_band]) i
              _ ≤ ∑ _i : B.ι, C_nonmax * V * Real.exp (θ * V * B.s_band) := by
                  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
                    (Real.exp_le_exp.mpr ?_) (mul_nonneg hC_nonmax_nn hV.le)
                  have hi := le_trans (B.le_g (xV n) i) hglow.le
                  exact mul_le_mul_of_nonneg_left hi (mul_nonneg hθ_pos.le hV.le)
              _ = c_pos := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hc_pos_def, hC_pos_def]
                  ring
          rw [hnotband, mul_zero, mul_zero, add_zero]
          exact mul_le_mul_of_nonneg_left (le_trans hLle hW_pos) (hp0 n)
        · -- In `[B.s_band, 3 * B.s_band)`: strict negative drift!
          push Not at hglow
          obtain ⟨i_max, hi_max⟩ := B.exists_eq_g (xV n)
          have hLW_neg : ∑ i : B.ι, N.observableGenerator κV (Wi i) n ≤
              -(θ * B.μ / 4) * V * Real.exp (θ * V * B.g (xV n)) := by
            let near := Finset.univ.filter fun i : B.ι =>
              B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q
            rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
              (fun i : B.ι => B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q)]
            have hnear_sum : ∑ i ∈ near, N.observableGenerator κV (Wi i) n ≤
                -(θ * B.μ / 2) * V * Real.exp (θ * V * B.g (xV n)) := by
              have hi_max_mem : i_max ∈ near := by
                simp only [near, Finset.mem_filter, Finset.mem_univ, true_and, hi_max]
                linarith [B.hη_gap]
              calc ∑ i ∈ near, N.observableGenerator κV (Wi i) n
                  ≤ ∑ i ∈ near, -(θ * B.μ / 2) * V * Wi i n := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    exact hgen_near n hreach hglow hg_lt3.le i (Finset.mem_filter.mp hi).2
                _ ≤ -(θ * B.μ / 2) * V * Wi i_max n := by
                    have hpos_sum : (θ * B.μ / 2) * V * Wi i_max n ≤
                        ∑ i ∈ near, (θ * B.μ / 2) * V * Wi i n :=
                      Finset.single_le_sum (f := fun i => (θ * B.μ / 2) * V * Wi i n)
                        (fun i _ => by positivity) hi_max_mem
                    have hneg_sum : ∑ i ∈ near, -(θ * B.μ / 2) * V * Wi i n =
                        -(∑ i ∈ near, (θ * B.μ / 2) * V * Wi i n) := by
                      rw [← Finset.sum_neg_distrib]
                      exact Finset.sum_congr rfl fun i _ => by ring
                    linarith only [hpos_sum, hneg_sum]
                _ = -(θ * B.μ / 2) * V * Real.exp (θ * V * B.g (xV n)) := by
                    dsimp [Wi]; rw [hi_max]
            have hfar_sum : ∑ i ∈ Finset.univ.filter (fun i : B.ι =>
                ¬ (B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q)),
                N.observableGenerator κV (Wi i) n ≤
                (θ * B.μ / 4) * V * Real.exp (θ * V * B.g (xV n)) := by
              calc ∑ i ∈ Finset.univ.filter (fun i : B.ι =>
                    ¬ (B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q)),
                    N.observableGenerator κV (Wi i) n
                  ≤ ∑ i ∈ Finset.univ.filter (fun i : B.ι =>
                    ¬ (B.g (xV n) - B.η_gap ≤ B.b i - ∑ q, B.a i q * xV n q)),
                    C_nonmax * V * (Real.exp (-θ * B.η_gap * V) *
                      Real.exp (θ * V * B.g (xV n))) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hnot : B.b i - ∑ q, B.a i q * xV n q < B.g (xV n) - B.η_gap :=
                      lt_of_not_ge (Finset.mem_filter.mp hi).2
                    have hWi_le : Wi i n ≤
                        Real.exp (-θ * B.η_gap * V) * Real.exp (θ * V * B.g (xV n)) := by
                      rw [← Real.exp_add]
                      refine Real.exp_le_exp.mpr ?_
                      have hmul := mul_le_mul_of_nonneg_left hnot.le (mul_nonneg hθ_pos.le hV.le)
                      linarith only [hmul]
                    exact le_trans (hgen_coarse n (by linarith only [hg_lt3, B.hs_band]) i)
                      (mul_le_mul_of_nonneg_left hWi_le (mul_nonneg hC_nonmax_nn hV.le))
                _ ≤ (Fintype.card B.ι : ℝ) * (C_nonmax * V *
                      (Real.exp (-θ * B.η_gap * V) * Real.exp (θ * V * B.g (xV n)))) := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                    exact_mod_cast Finset.card_filter_le _ _
                _ = ((Fintype.card B.ι : ℝ) * C_nonmax * Real.exp (-θ * B.η_gap * V)) *
                      (V * Real.exp (θ * V * B.g (xV n))) := by ring
                _ ≤ (θ * B.μ / 4) * (V * Real.exp (θ * V * B.g (xV n))) :=
                    mul_le_mul_of_nonneg_right hnonmax (by positivity)
                _ = (θ * B.μ / 4) * V * Real.exp (θ * V * B.g (xV n)) := by ring
            linarith only [hnear_sum, hfar_sum]
          have hband_bound : N.observableGenerator κV f n + c_neg * bandInd n ≤ c_pos := by
            dsimp [bandInd]
            split_ifs with hband
            · rw [mul_one]
              have hexp_ge : Real.exp (2 * θ * V * B.s_band) ≤ Real.exp (θ * V * B.g (xV n)) := by
                refine Real.exp_le_exp.mpr ?_
                have hmul := mul_le_mul_of_nonneg_left hband.1 (mul_nonneg hθ_pos.le hV.le)
                linarith only [hmul]
              have hneg_le : N.observableGenerator κV f n ≤ -c_neg := by
                rw [hc_neg_def]
                have hmul := mul_le_mul_of_nonneg_left hexp_ge
                  (mul_nonneg (div_nonneg (mul_nonneg hθ_pos.le B.hμ.le) (by norm_num : (0 : ℝ) ≤ 4)) hV.le)
                linarith only [hLle, hLW_neg, hmul]
              linarith only [hneg_le, hc_pos_nn]
            · rw [mul_zero, add_zero]
              have hneg0 : -(θ * B.μ / 4) * V * Real.exp (θ * V * B.g (xV n)) ≤ 0 := by
                have : 0 ≤ (θ * B.μ / 4) * V * Real.exp (θ * V * B.g (xV n)) := by positivity
                linarith only [this]
              linarith only [hLle, hLW_neg, hneg0, hc_pos_nn]
          have hmul := mul_le_mul_of_nonneg_left hband_bound (hp0 n)
          linarith only [hmul]
    · -- Off the support of `p`: `p n = 0`
      rw [hpsupp n hreach]
      simp
  -- 5. Sum over all `n` using the finite-support stationarity identity
  have hL_zero : ∑' n, p n * N.observableGenerator κV f n = 0 :=
    tsum_mul_observableGenerator_eq_zero_of_eventually_const N κV hpcme f L_cap hfin
  have hL_summable : Summable fun n => p n * N.observableGenerator κV f n := by
    have hsupp_gen : {n : S → ℕ | N.observableGenerator κV f n ≠ 0}.Finite := by
      let S_pre : Finset (S → ℕ) :=
        hfin.toFinset ∪ Finset.univ.biUnion fun r : N.R =>
          hfin.toFinset.image fun m => N.predCount m r
      refine S_pre.finite_toSet.subset fun n hn => ?_
      by_contra hnot
      apply hn
      unfold observableGenerator
      refine Finset.sum_eq_zero fun r _ => ?_
      have hfn : f n = L_cap := by
        by_contra hne
        exact hnot (Finset.mem_union_left _ (hfin.mem_toFinset.mpr hne))
      by_cases hen : N.Enabled n r
      · have hfr : f (N.fireCount n r) = L_cap := by
          by_contra hne
          apply hnot
          refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_univ r, ?_⟩)
          exact Finset.mem_image.mpr ⟨N.fireCount n r, hfin.mem_toFinset.mpr hne,
            N.predCount_fireCount hen⟩
        rw [hfn, hfr, sub_self, mul_zero]
      · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κV n r hen, zero_mul]
    refine summable_of_ne_finset_zero (s := hsupp_gen.toFinset) fun n hn => ?_
    have h0 : N.observableGenerator κV f n = 0 := by
      by_contra hne
      exact hn (hsupp_gen.mem_toFinset.mpr hne)
    rw [h0, mul_zero]
  have hband_summable : Summable fun n => p n * bandInd n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hp0 n) (by dsimp [bandInd]; split_ifs <;> norm_num))
      (fun n => by dsimp [bandInd]; split_ifs <;> linarith [hp0 n]) hpsum.summable
  have hrhs_summable : Summable fun n => p n * c_pos := hpsum.summable.mul_right c_pos
  have htsum_le := (hL_summable.add (hband_summable.mul_left c_neg)).tsum_le_tsum
    hpointwise hrhs_summable
  rw [hL_summable.tsum_add (hband_summable.mul_left c_neg), hL_zero, zero_add,
    tsum_mul_left, tsum_mul_right, hpsum.tsum_eq, one_mul] at htsum_le
  -- 6. Divide by `c_neg` and apply `hratio`
  have hband_eq : (∑' n, if 2 * B.s_band ≤ B.g (fun q => (n q : ℝ) / V) ∧
      B.g (fun q => (n q : ℝ) / V) ≤ (5 / 2) * B.s_band then p n else 0) =
      ∑' n, p n * bandInd n := by
    refine tsum_congr fun n => ?_
    dsimp [bandInd, xV]
    split_ifs <;> ring
  rw [hband_eq]
  have hdiv : ∑' n, p n * bandInd n ≤ c_pos / c_neg := (le_div_iff₀' hc_neg_pos).mpr htsum_le
  refine hdiv.trans ?_
  rw [div_le_iff₀ hc_neg_pos, hc_pos_def, hc_neg_def]
  have hexp_comb : Real.exp (-b_exp * V) * Real.exp (2 * θ * V * B.s_band) =
      Real.exp (b_exp * V) * Real.exp (θ * V * B.s_band) := by
    rw [← Real.exp_add, ← Real.exp_add, hb_exp_def]
    congr 1; ring
  calc C_pos * V * Real.exp (θ * V * B.s_band)
      ≤ ((θ * B.μ / 4) * Real.exp (b_exp * V)) * V * Real.exp (θ * V * B.s_band) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hratio hV.le)
          (Real.exp_pos _).le
    _ = (θ * B.μ / 4) * V * (Real.exp (b_exp * V) * Real.exp (θ * V * B.s_band)) := by ring
    _ = (θ * B.μ / 4) * V * (Real.exp (-b_exp * V) * Real.exp (2 * θ * V * B.s_band)) := by
        rw [hexp_comb]
    _ = Real.exp (-b_exp * V) * ((θ * B.μ / 4) * V * Real.exp (2 * θ * V * B.s_band)) := by ring

end CRNT.Network.StationaryPermanence
