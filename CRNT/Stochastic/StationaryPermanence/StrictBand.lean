import CRNT.Persistence.WeaklyReversiblePermanence
import CRNT.Stochastic.StationaryPermanence.AnchoredLaw

/-!
# Strict inward-drift band around the absorbing compact set

Step A of `docs/stochastic-permanence-plan.md`, proved for **all** weakly reversible mass-action
networks (no conservativity hypothesis required) using `weaklyReversible_genuinePermanent`,
`exists_compact_wr_family`, and `dot_massActionField_pos_of_weaklyReversible`.

Given a weakly reversible network `N`, positive rates `κ`, and a positive limiting concentration
`xstar`, `exists_strictBand` produces:
* a finite family of inward normals `a : ι → S → ℝ` and offsets `b : ι → ℝ`, defining
  `g x = max_i (b i - ∑ s, a i s * x s)`;
* a band width `s_band > 0` such that `{g ≤ 4 * s_band}` is compact inside `(0, ∞)^S` (with
  uniform positive coordinate bounds `lo_in ≤ x s ≤ hi_in`);
* the classwise compact absorbing set `K ⊆ positiveCompatibilityClass xstar` inside `{g ≤ 0}`;
* uniform constants `μ > 0`, `η_gap > 0`, `δ_class > 0` such that on any nearby compatibility
  class `y + S` (`‖y - xstar‖_∞ ≤ δ_class`) and any `x` in the band `s_band ≤ g x ≤ 3 * s_band`,
  every `η_gap`-near-maximizer `i` satisfies `a i · F_κ(x) ≥ μ`.
-/

open Finset Real Filter Topology Set CRNT.Persistence
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Bundled strict inward-drift band data around the classwise absorbing compact set. -/
structure StrictBandData (N : Network S) (κ : N.RateConstants) (xstar : Concentration S) where
  ι : Type
  [fintype_ι : Fintype ι]
  [nonempty_ι : Nonempty ι]
  a : ι → S → ℝ
  b : ι → ℝ
  s_band : ℝ
  hs_band : 0 < s_band
  lo_in : ℝ
  hi_in : ℝ
  hlo_in : 0 < lo_in
  hlo_hi : lo_in ≤ hi_in
  K : Set (Concentration S)
  hK_compact : IsCompact K
  hK_sub : K ⊆ N.positiveCompatibilityClass xstar
  hK_absorb : ∀ x₀ ∈ N.positiveCompatibilityClass xstar, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
    (∀ t, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField κ (Γ t)) t) →
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → Γ t ∈ K
  μ : ℝ
  η_gap : ℝ
  δ_class : ℝ
  hμ : 0 < μ
  hη_gap : 0 < η_gap
  hδ_class : 0 < δ_class
  hcompact : ∀ x : Concentration S,
    (∀ i : ι, b i - ∑ q, a i q * x q ≤ 4 * s_band) → ∀ q, lo_in ≤ x q ∧ x q ≤ hi_in
  hK_inside : ∀ x ∈ K, ∀ i : ι, b i - ∑ q, a i q * x q ≤ 0
  hxstar_inside : ∀ i : ι, b i - ∑ q, a i q * xstar q < 0
  hdrift : ∀ x y : Concentration S,
    (∀ q, |y q - xstar q| ≤ δ_class) →
    (x - y ∈ N.stoichSubspace) →
    (∃ i₀ : ι, s_band ≤ b i₀ - ∑ q, a i₀ q * x q) →
    (∀ i : ι, b i - ∑ q, a i q * x q ≤ 3 * s_band) →
    ∀ i : ι,
      (∀ j : ι, b j - ∑ q, a j q * x q - η_gap ≤ b i - ∑ q, a i q * x q) →
      μ ≤ ∑ q, a i q * N.massActionVectorField κ x q

attribute [instance] StrictBandData.fintype_ι StrictBandData.nonempty_ι

/-- The piecewise-linear band function `g(x) = max_i (b i - a_i · x)`. -/
def StrictBandData.g {N : Network S} {κ : N.RateConstants} {xstar : Concentration S}
    (B : StrictBandData N κ xstar) (x : Concentration S) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => B.b i - ∑ q, B.a i q * x q

theorem StrictBandData.le_g {N : Network S} {κ : N.RateConstants} {xstar : Concentration S}
    (B : StrictBandData N κ xstar) (x : Concentration S) (i : B.ι) :
    B.b i - ∑ q, B.a i q * x q ≤ B.g x :=
  Finset.le_sup' (f := fun j => B.b j - ∑ q, B.a j q * x q) (Finset.mem_univ i)

theorem StrictBandData.g_le_iff {N : Network S} {κ : N.RateConstants} {xstar : Concentration S}
    (B : StrictBandData N κ xstar) (x : Concentration S) (c : ℝ) :
    B.g x ≤ c ↔ ∀ i : B.ι, B.b i - ∑ q, B.a i q * x q ≤ c := by
  simp [StrictBandData.g, Finset.sup'_le_iff]

theorem StrictBandData.exists_eq_g {N : Network S} {κ : N.RateConstants} {xstar : Concentration S}
    (B : StrictBandData N κ xstar) (x : Concentration S) :
    ∃ i : B.ι, B.b i - ∑ q, B.a i q * x q = B.g x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j => B.b j - ∑ q, B.a j q * x q)
  exact ⟨i, hi.symm⟩

theorem StrictBandData.continuous_g {N : Network S} {κ : N.RateConstants} {xstar : Concentration S}
    (B : StrictBandData N κ xstar) : Continuous B.g := by
  unfold StrictBandData.g
  refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ => ?_
  exact continuous_const.sub (continuous_finsetSum _ fun q _ =>
    continuous_const.mul (continuous_apply q))

/-- If `a` is orthogonal to every reaction vector, then `a · x = a · y` whenever `x - y ∈ S`. -/
private theorem dot_eq_of_sub_mem_stoichSubspace {N : Network S} {a : S → ℝ}
    (horth : ∀ r : N.R, ∑ q, a q * N.reactionVector r q = 0)
    {x y : Concentration S} (hxy : x - y ∈ N.stoichSubspace) :
    ∑ q, a q * x q = ∑ q, a q * y q := by
  have hzero : ∑ q, a q * (x - y) q = 0 := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hxy
    · rintro _ ⟨r, rfl⟩
      exact horth r
    · simp
    · intro u v _ _ hu hv
      have : ∑ q, a q * (u + v) q = (∑ q, a q * u q) + ∑ q, a q * v q := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun q _ => by simp [mul_add]
      linarith
    · intro c u _ hu
      have : ∑ q, a q * (c • u) q = c * ∑ q, a q * u q := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [this, hu, mul_zero]
  have hsub : ∑ q, a q * x q - ∑ q, a q * y q = ∑ q, a q * (x - y) q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ => by simp only [Pi.sub_apply]; ring
  linarith

/-- **Existence of a strict inward-drift band** for any weakly reversible mass-action network,
positive rate constants `κ`, and positive anchor concentration `xstar`. -/
theorem exists_strictBand (N : Network S) [Nonempty S] (hWR : N.WeaklyReversible)
    (κ : N.RateConstants) (xstar : Concentration S) (hxstar : xstar.Positive) :
    Nonempty (StrictBandData N κ xstar) := by
  classical
  -- 1. Absorbing compact set `K ⊆ positiveCompatibilityClass xstar`
  obtain ⟨K, hK_cpt, hK_sub, hK_abs⟩ := N.weaklyReversible_genuinePermanent hWR κ xstar hxstar
  -- 2. Symmetrized complex-difference set `H` and slack `δ` with factor 2 for strict drift
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card S = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
  obtain e : S ≃ Fin n := Fintype.equivFinOfCardEq hn
  let D : Complex S × Complex S → Fin n → ℝ :=
    fun p q => ((p.1 (e.symm q) : ℝ) - p.2 (e.symm q))
  let H : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
      fun σ => (N.complexes ×ˢ N.complexes).image fun p => D p ∘ σ
  have hsym : ∀ h ∈ H, ∀ σ' : Equiv.Perm (Fin n), h ∘ σ' ∈ H := by
    intro h hh σ'
    simp only [H, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hh ⊢
    obtain ⟨σ, p, hp, rfl⟩ := hh
    exact ⟨σ * σ', p, hp, by funext q; simp⟩
  have hDmem : ∀ c ∈ N.complexes, ∀ c' ∈ N.complexes, D (c, c') ∈ H := by
    intro c hc c' hc'
    simp only [H, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨1, (c, c'), Finset.mem_product.mpr ⟨hc, hc'⟩, by funext q; simp⟩
  obtain ⟨ρ, hρ, hκb⟩ := N.exists_rate_bounds κ
  set δ : ℝ := 2 * (Fintype.card N.R : ℝ) / ρ ^ 2 with hδdef
  have hδ2 : ∀ i j : N.R, 2 * (Fintype.card N.R : ℝ) * κ.k i ≤ exp δ * κ.k j := by
    intro i j
    have hR : (0 : ℝ) ≤ 2 * (Fintype.card N.R : ℝ) := by positivity
    have hki : κ.k i ≤ 1 / ρ := (hκb i).2
    have hkj : ρ ≤ κ.k j := (hκb j).1
    have hδle : δ ≤ exp δ := by linarith [add_one_le_exp δ]
    have h1 : 2 * (Fintype.card N.R : ℝ) * κ.k i ≤ 2 * (Fintype.card N.R : ℝ) * (1 / ρ) :=
      mul_le_mul_of_nonneg_left hki hR
    have h2 : 2 * (Fintype.card N.R : ℝ) * (1 / ρ) = δ * ρ := by rw [hδdef]; field_simp
    have h3 : δ * ρ ≤ exp δ * κ.k j := mul_le_mul hδle hkj hρ.le (exp_pos δ).le
    linarith
  -- 3. Monotone family of compact WR regions
  obtain ⟨ι, hFι, hNι, a_fin, bf, Λ_min, hΛ_min2, hbf_anti, _, hbf_strict, hslice⟩ :=
    exists_compact_wr_family hn1 H hsym δ
  have : Fintype ι := hFι
  have : Nonempty ι := hNι
  let a : ι → S → ℝ := fun i s => a_fin i (e s)
  have hdot : ∀ i (x : S → ℝ), fdot (a_fin i) (x ∘ e.symm) = ∑ q, a i q * x q := by
    intro i x
    unfold fdot
    rw [← Equiv.sum_comp e]
    simp [a]
  have htrlog : ∀ (h : Fin n → ℝ) (x : S → ℝ),
      ∑ q, h q * log (x (e.symm q)) = ∑ s, h (e s) * log (x s) := by
    intro h x
    rw [← Equiv.sum_comp e (fun q => h q * log (x (e.symm q)))]
    simp
  -- 4. Choose a single `Λ ≥ Λ_min` strictly enclosing the compact set `insert xstar K`
  set K' : Set (Concentration S) := insert xstar K with hK'def
  have hK'_cpt : IsCompact K' := hK_cpt.insert xstar
  have hK'_pos : ∀ x ∈ K', x.Positive := by
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxK
    · exact hxstar
    · exact (hK_sub hxK).2
  have hcover : K' ⊆ ⋃ (Λ : {Λ : ℝ // Λ_min ≤ Λ}),
      {x : Concentration S | ∀ i : ι, bf Λ.1 i < ∑ q, a i q * x q} := by
    intro x hx
    obtain ⟨Λ_x, hΛ_x_min, hΛ_x⟩ := hbf_strict (x ∘ e.symm) (fun q => hK'_pos x hx (e.symm q))
    refine Set.mem_iUnion.mpr ⟨⟨Λ_x, hΛ_x_min⟩, fun i => ?_⟩
    rw [← hdot]
    exact hΛ_x Λ_x le_rfl i
  have hopen : ∀ Λ : {Λ : ℝ // Λ_min ≤ Λ},
      IsOpen {x : Concentration S | ∀ i : ι, bf Λ.1 i < ∑ q, a i q * x q} := by
    intro Λ
    have heq : {x : Concentration S | ∀ i : ι, bf Λ.1 i < ∑ q, a i q * x q} =
        ⋂ i : ι, {x : Concentration S | bf Λ.1 i < ∑ q, a i q * x q} := by
      ext x; simp
    rw [heq]
    refine isOpen_iInter_of_finite fun i => isOpen_lt continuous_const
      (continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_apply q))
  obtain ⟨T_cov, hT_cov⟩ := hK'_cpt.elim_finite_subcover _ hopen hcover
  set Λ : ℝ := max Λ_min (T_cov.sup' (by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hxmem : xstar ∈ K' := Set.mem_insert xstar K
    have := hT_cov hxmem
    simp [hemp] at this) (fun L => L.1)) with hΛ_def
  have hΛ_min : Λ_min ≤ Λ := le_max_left _ _
  have hK'_strict : ∀ x ∈ K', ∀ i : ι, bf Λ i < ∑ q, a i q * x q := by
    intro x hx i
    have hxT := hT_cov hx
    simp only [Set.mem_iUnion] at hxT
    obtain ⟨L, hLT, hLx⟩ := hxT
    have hLle : L.1 ≤ Λ := le_trans (Finset.le_sup' (f := fun M : {Λ : ℝ // Λ_min ≤ Λ} => M.1) hLT)
      (le_max_right _ _)
    have hbfle : bf Λ i ≤ bf L.1 i := hbf_anti i L.2 hΛ_min hLle
    linarith [hLx i]
  -- 5. Slice parameters at `Λ` and compactness of `{g ≤ 4 * s_band}` inside `(0, ∞)^S`
  set b : ι → ℝ := bf Λ with hb_def
  obtain ⟨R', η, hR'_pos, _, _, _, hbox_outer, hval⟩ := hslice Λ hΛ_min
  set s_band : ℝ := R' / 4 with hs_band_def
  have hs_band : 0 < s_band := by positivity
  set Outer : Set (Concentration S) :=
    {x : Concentration S | ∀ i : ι, b i - ∑ q, a i q * x q ≤ 4 * s_band} with hOuter_def
  have hOuter_pos_hi : ∀ x ∈ Outer, ∀ q, 0 < x q ∧ x q ≤ 2 * Λ := by
    intro x hx q
    have h1 : ∀ i, bf Λ i - R' ≤ fdot (a_fin i) (x ∘ e.symm) := fun i => by
      rw [hdot]; have := hx i; simp only [b, s_band] at this; linarith
    simpa using hbox_outer (x ∘ e.symm) h1 (e q)
  have hOuter_closed : IsClosed Outer := by
    have heq : Outer = ⋂ i : ι, {x : Concentration S | b i - ∑ q, a i q * x q ≤ 4 * s_band} := by
      ext x; simp [Outer]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le
      (continuous_const.sub (continuous_finsetSum _ fun q _ =>
        continuous_const.mul (continuous_apply q))) continuous_const
  have hOuter_sub_Icc : Outer ⊆ Set.Icc (0 : Concentration S) (fun _ => 2 * Λ) := by
    intro x hx
    exact ⟨fun q => (hOuter_pos_hi x hx q).1.le, fun q => (hOuter_pos_hi x hx q).2⟩
  have hOuter_cpt : IsCompact Outer := isCompact_Icc.of_isClosed_subset hOuter_closed hOuter_sub_Icc
  have hxstar_mem_Outer : xstar ∈ Outer := fun i => by
    have := hK'_strict xstar (Set.mem_insert xstar K) i
    simp only [b]; linarith
  -- Positive uniform lower bound `lo_in > 0` on `Outer`
  have hcoord_min : ∀ q : S, ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Outer, c ≤ x q := by
    intro q
    obtain ⟨xmin, hxmin_mem, hxmin⟩ := hOuter_cpt.exists_isMinOn ⟨xstar, hxstar_mem_Outer⟩
      (continuous_apply q).continuousOn
    exact ⟨xmin q, (hOuter_pos_hi xmin hxmin_mem q).1, fun x hx => hxmin hx⟩
  choose lo_q hlo_q_pos hlo_q_le using hcoord_min
  set lo_in : ℝ := Finset.univ.inf' Finset.univ_nonempty lo_q with hlo_in_def
  have hlo_in : 0 < lo_in := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ => hlo_q_pos q
  set hi_in : ℝ := max lo_in (2 * Λ) with hhi_in_def
  have hlo_hi : lo_in ≤ hi_in := le_max_left _ _
  have hcompact : ∀ x : Concentration S,
      (∀ i : ι, b i - ∑ q, a i q * x q ≤ 4 * s_band) → ∀ q, lo_in ≤ x q ∧ x q ≤ hi_in := by
    intro x hx q
    refine ⟨le_trans (Finset.inf'_le lo_q (Finset.mem_univ q)) (hlo_q_le q x hx),
      le_trans (hOuter_pos_hi x hx q).2 (le_max_right _ _)⟩
  -- 6. Strict inward drift at exact maximizers on `xstar + S` in `[s_band, 3 * s_band]`
  have hstrict_exact : ∀ x : Concentration S, x - xstar ∈ N.stoichSubspace →
      ∀ i : ι,
      s_band ≤ b i - ∑ q, a i q * x q →
      b i - ∑ q, a i q * x q ≤ 3 * s_band →
      (∀ j : ι, b j - ∑ q, a j q * x q ≤ b i - ∑ q, a i q * x q) →
      0 < ∑ q, a i q * N.massActionVectorField κ x q := by
    intro x hxs i hlo hhi hmax
    set σ : ℝ := b i - ∑ q, a i q * x q with hσ_def
    have hσ0 : 0 ≤ σ := by linarith
    have hσR : σ ≤ R' := by simp only [s_band] at hhi; linarith
    have hx_outer : x ∈ Outer := fun j => by linarith [hmax j]
    have hx_pos : x.Positive := fun q => (hOuter_pos_hi x hx_outer q).1
    have hxfac : ∀ j, bf Λ j - σ ≤ fdot (a_fin j) (x ∘ e.symm) := fun j => by
      rw [hdot]; have := hmax j; simp only [b] at this hσ_def; linarith
    have hact : fdot (a_fin i) (x ∘ e.symm) = bf Λ i - σ := by
      rw [hdot]; simp only [b] at hσ_def; linarith
    have hvalid : ∀ c₁ ∈ N.complexes, ∀ c₂ ∈ N.complexes,
        ∑ q, a i q * ((c₁ q : ℝ) - c₂ q) < 0 →
        δ ≤ ∑ q, ((c₁ q : ℝ) - c₂ q) * log (x q) := by
      intro c₁ hc₁ c₂ hc₂ hneg
      have hdotD : fdot (a_fin i) (D (c₁, c₂)) = ∑ q, a i q * ((c₁ q : ℝ) - c₂ q) := by
        have : D (c₁, c₂) = (fun s => ((c₁ s : ℝ) - c₂ s)) ∘ e.symm := rfl
        rw [this, hdot]
      have hv := hval σ hσ0 hσR (x ∘ e.symm) hxfac i hact (D (c₁, c₂)) (hDmem c₁ hc₁ c₂ hc₂)
        (by rw [hdotD]; exact hneg)
      simp only [Function.comp_apply] at hv
      rw [htrlog] at hv
      simpa [D] using hv
    have hne : ∃ r : N.R, ∑ q, a i q * N.reactionVector r q ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have heq := dot_eq_of_sub_mem_stoichSubspace hcon hxs
      have hxst := hK'_strict xstar (Set.mem_insert xstar K) i
      linarith
    exact N.dot_massActionField_pos_of_weaklyReversible κ hWR hx_pos (a i) δ hδ2 hvalid hne
  -- 7. Compactness upgrade to uniform `(μ, η_gap, δ_class)` for nearby classes & near-maximizers
  have hunif : ∃ ε : ℝ, 0 < ε ∧
      ∀ x y : Concentration S,
        (∀ q, |y q - xstar q| ≤ ε) →
        (x - y ∈ N.stoichSubspace) →
        (∃ i₀ : ι, s_band ≤ b i₀ - ∑ q, a i₀ q * x q) →
        (∀ j : ι, b j - ∑ q, a j q * x q ≤ 3 * s_band) →
        ∀ i : ι,
          (∀ j : ι, b j - ∑ q, a j q * x q - ε ≤ b i - ∑ q, a i q * x q) →
          ε ≤ ∑ q, a i q * N.massActionVectorField κ x q := by
    by_contra hcon
    push Not at hcon
    have hseq : ∀ k : ℕ, ∃ (x y : Concentration S) (i : ι),
        (∀ q, |y q - xstar q| ≤ 1 / ((k : ℝ) + 1)) ∧
        (x - y ∈ N.stoichSubspace) ∧
        (∃ i₀ : ι, s_band ≤ b i₀ - ∑ q, a i₀ q * x q) ∧
        (∀ j : ι, b j - ∑ q, a j q * x q ≤ 3 * s_band) ∧
        (∀ j : ι, b j - ∑ q, a j q * x q - 1 / ((k : ℝ) + 1) ≤ b i - ∑ q, a i q * x q) ∧
        ∑ q, a i q * N.massActionVectorField κ x q < 1 / ((k : ℝ) + 1) := by
      intro k
      obtain ⟨x, y, hy, hxy, hi0, hhi, i, hnear, hlt⟩ :=
        hcon (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨x, y, i, hy, hxy, hi0, hhi, hnear, hlt⟩
    choose xs ys is hys hxys hi0s hhis hnears hlts using hseq
    have hxs_mem : ∀ k, xs k ∈ Outer := fun k j => by linarith [hhis k j]
    -- Extract a subsequence along which `xs` converges and `is` is constant
    obtain ⟨x_lim, hx_lim_mem, φ₁, hφ₁_mono, hφ₁_tendsto⟩ :=
      hOuter_cpt.tendsto_subseq hxs_mem
    obtain ⟨i_lim, hinf⟩ := Finite.exists_infinite_fiber (fun k => is (φ₁ k))
    have hfreq : ∃ᶠ k in atTop, is (φ₁ k) = i_lim := by
      rw [Filter.frequently_atTop]
      intro N₀
      obtain ⟨k, hk_mem, hk_ge⟩ := (Set.infinite_coe_iff.mp hinf).exists_gt N₀
      exact ⟨k, le_of_lt hk_ge, Set.mem_singleton_iff.mp hk_mem⟩
    obtain ⟨ψ, hψ_mono, hψ_eq⟩ := extraction_of_frequently_atTop hfreq
    let φ : ℕ → ℕ := φ₁ ∘ ψ
    have hφ_mono : StrictMono φ := hφ₁_mono.comp hψ_mono
    have hφ_tendsto : Tendsto (fun k => xs (φ k)) atTop (𝓝 x_lim) :=
      hφ₁_tendsto.comp hψ_mono.tendsto_atTop
    have hε_zero : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop
    -- `ys (φ k) → xstar`
    have hy_tendsto : Tendsto (fun k => ys (φ k)) atTop (𝓝 xstar) := by
      rw [tendsto_pi_nhds]
      intro q
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero_norm' (a := fun k => 1 / ((φ k : ℝ) + 1)) ?_ hε_zero
      exact Filter.Eventually.of_forall fun k => by
        rw [Real.norm_eq_abs, abs_norm, Real.norm_eq_abs]; exact hys (φ k) q
    -- `x_lim - xstar ∈ N.stoichSubspace` since `stoichSubspace` is closed
    have hS_closed : IsClosed (N.stoichSubspace : Set (Concentration S)) :=
      N.stoichSubspace.isClosed_of_finiteDimensional
    have hxlim_sub : x_lim - xstar ∈ N.stoichSubspace :=
      hS_closed.mem_of_tendsto (hφ_tendsto.sub hy_tendsto)
        (Filter.Eventually.of_forall fun k => hxys (φ k))
    -- Limits of dot products
    have hdot_lim : ∀ j : ι, Tendsto (fun k => b j - ∑ q, a j q * xs (φ k) q) atTop
        (𝓝 (b j - ∑ q, a j q * x_lim q)) := fun j =>
      tendsto_const_nhds.sub (tendsto_finsetSum _ fun q _ =>
        tendsto_const_nhds.mul ((tendsto_pi_nhds.mp hφ_tendsto) q))
    -- `b j - a j · x_lim ≤ b i_lim - a i_lim · x_lim`
    have hmax_lim : ∀ j : ι, b j - ∑ q, a j q * x_lim q ≤ b i_lim - ∑ q, a i_lim q * x_lim q := by
      intro j
      have h1 : Tendsto (fun k => b j - ∑ q, a j q * xs (φ k) q - 1 / ((φ k : ℝ) + 1)) atTop
          (𝓝 (b j - ∑ q, a j q * x_lim q - 0)) := (hdot_lim j).sub hε_zero
      rw [sub_zero] at h1
      exact le_of_tendsto_of_tendsto h1 (hdot_lim i_lim) (Filter.Eventually.of_forall fun k => by
        have := hnears (φ k) j
        rwa [show is (φ k) = i_lim from hψ_eq k] at this)
    -- `s_band ≤ b i_lim - a i_lim · x_lim ≤ 3 * s_band`
    have hlo_lim : s_band ≤ b i_lim - ∑ q, a i_lim q * x_lim q := by
      have h1 : Tendsto (fun k => s_band - 1 / ((φ k : ℝ) + 1)) atTop (𝓝 (s_band - 0)) :=
        tendsto_const_nhds.sub hε_zero
      rw [sub_zero] at h1
      refine le_of_tendsto_of_tendsto h1 (hdot_lim i_lim) (Filter.Eventually.of_forall fun k => ?_)
      obtain ⟨i₀, hi₀⟩ := hi0s (φ k)
      have h2 := hnears (φ k) i₀
      rw [show is (φ k) = i_lim from hψ_eq k] at h2
      linarith
    have hhi_lim : b i_lim - ∑ q, a i_lim q * x_lim q ≤ 3 * s_band :=
      le_of_tendsto (hdot_lim i_lim) (Filter.Eventually.of_forall fun k => hhis (φ k) i_lim)
    -- `a i_lim · F(x_lim) ≤ 0`
    have hF_lim : Tendsto (fun k => ∑ q, a i_lim q * N.massActionVectorField κ (xs (φ k)) q) atTop
        (𝓝 (∑ q, a i_lim q * N.massActionVectorField κ x_lim q)) := by
      have hcont : Continuous (fun x : Concentration S =>
          ∑ q, a i_lim q * N.massActionVectorField κ x q) :=
        continuous_finsetSum _ fun q _ =>
          continuous_const.mul ((continuous_apply q).comp (N.contDiff_massActionVectorField κ).continuous)
      exact (hcont.tendsto x_lim).comp hφ_tendsto
    have hle0 : ∑ q, a i_lim q * N.massActionVectorField κ x_lim q ≤ 0 :=
      le_of_tendsto_of_tendsto hF_lim hε_zero (Filter.Eventually.of_forall fun k => by
        have := hlts (φ k)
        rw [show is (φ k) = i_lim from hψ_eq k] at this
        exact le_of_lt this)
    -- Contradiction with strict positivity at exact maximizer
    have hpos := hstrict_exact x_lim hxlim_sub i_lim hlo_lim hhi_lim hmax_lim
    linarith
  obtain ⟨ε, hε, hdrift⟩ := hunif
  exact ⟨{
    ι := ι
    a := a
    b := b
    s_band := s_band
    hs_band := hs_band
    lo_in := lo_in
    hi_in := hi_in
    hlo_in := hlo_in
    hlo_hi := hlo_hi
    K := K
    hK_compact := hK_cpt
    hK_sub := hK_sub
    hK_absorb := hK_abs
    μ := ε
    η_gap := ε
    δ_class := ε
    hμ := hε
    hη_gap := hε
    hδ_class := hε
    hcompact := hcompact
    hK_inside := fun x hx i => by linarith [hK'_strict x (Set.mem_insert_of_mem xstar hx) i]
    hxstar_inside := fun i => by
      have := hK'_strict xstar (Set.mem_insert xstar K) i
      simp only [b]; linarith
    hdrift := hdrift
  }⟩

end CRNT.Network.StationaryPermanence
