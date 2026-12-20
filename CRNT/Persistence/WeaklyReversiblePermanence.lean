import CRNT.Persistence.ConservativeEndotacticPermanence
import CRNT.Persistence.UnconditionalWRPersistence

/-!
# Unconditional classwise uniform permanence for all weakly reversible mass-action systems

For **every** finite weakly reversible mass-action chemical reaction network `N` (arbitrary species
dimension `S`, arbitrary stoichiometric dimension, arbitrary linkage-class count, arbitrary
deficiency, **without** any conservativity, subconservativity, or complex-balance hypothesis) and
any rate band `[ρ, 1/ρ]` (`ρ > 0`):

Every positive stoichiometric compatibility class `P = N.positiveCompatibilityClass xref` contains a
**single compact convex absorbing set** `K ⊆ P` (depending only on `N`, `ρ`, and the class, and
independent of the starting point `x₀ ∈ P`, the time-varying rate profile `κ(t) ∈ [ρ, 1/ρ]`, and
the trajectory `Γ`) such that every forward solution starting in `P` eventually enters and remains
in `K` (`weaklyReversible_permanent_varK_convex`, `weaklyReversible_permanent_varK`, and fixed-rate
`weaklyReversible_genuinePermanent`).

This independently formalizes under MIT the full classwise uniform permanence theorem for general
(non-conservative) weakly reversible mass-action systems by combining:
* `exists_compact_wr_family` (`CRNT.Persistence.CompactWRRegion`), which produces a fixed finite
  family of inward normals and antitone continuous offsets `bf Λ` on `[Λ_min, ∞)`;
* `weaklyReversible_confined_varK_uniform` (`CRNT.Persistence.UnconditionalWRPersistence`), which
  confines each individual trajectory to a compact positive box;
* `dot_massActionField_pos_of_weaklyReversible`, which upgrades `dot_massActionField_nonneg_of_weaklyReversible`
  to strict inward drift on every active facet not orthogonal to the stoichiometric subspace by
  perturbing a single non-orthogonal reaction rate by a factor of `2`;
* `eventually_mem_of_monotone_family_vel` (`CRNT.Persistence.TwoSpeciesPermanence`), which drives
  every trajectory from its initial scale `Λ_x` down to the classwise target scale `Λ_t`.

Nothing here is an axiom or a `sorry`.
-/

namespace CRNT
namespace Network

open Finset Real Filter Topology CRNT.Persistence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Strict weakly reversible field condition.** If `exp δ` dominates `2 * |R|` times every ratio
of rate constants and `a` is not orthogonal to all reaction vectors, then the weakly reversible
mass-action field has strictly positive component along `a` at every positive state satisfying the
logarithmic validity condition. -/
theorem dot_massActionField_pos_of_weaklyReversible (N : Network S) (κ : N.RateConstants)
    (hwr : N.WeaklyReversible) {x : Concentration S} (hx : x.Positive) (a : S → ℝ) (δ : ℝ)
    (hδ : ∀ i j : N.R, 2 * (Fintype.card N.R : ℝ) * κ.k i ≤ exp δ * κ.k j)
    (hvalid : ∀ c ∈ N.complexes, ∀ c' ∈ N.complexes,
      ∑ s, a s * ((c s : ℝ) - c' s) < 0 → δ ≤ ∑ s, ((c s : ℝ) - c' s) * log (x s))
    (hne : ∃ r : N.R, ∑ s, a s * N.reactionVector r s ≠ 0) :
    0 < ∑ s, a s * N.massActionVectorField κ x s := by
  obtain ⟨r₀, hr₀⟩ := hne
  have hexp : ∀ κ' : N.RateConstants,
      ∑ s, a s * N.massActionVectorField κ' x s =
        ∑ r : N.R, κ'.k r * ((N.reaction r).source.massActionMonomial x *
          ∑ s, a s * N.reactionVector r s) := by
    intro κ'
    simp only [massActionVectorField_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r _ => ?_
    simp only [massActionRate]
    refine sum_congr rfl fun s _ => ?_
    ring
  have hmono_pos : 0 < (N.reaction r₀).source.massActionMonomial x :=
    Complex.massActionMonomial_pos hx _
  have hkr₀_pos : 0 < κ.k r₀ := κ.positive r₀
  rcases lt_or_gt_of_ne hr₀ with hlt | hgt
  · -- Double the rate of `r₀`: ratio increases by at most 2, and `F_κ - F_{κ'} > 0`.
    let κ' : N.RateConstants :=
      ⟨fun r => if r = r₀ then 2 * κ.k r else κ.k r,
       fun r => by split_ifs <;> linarith [κ.positive r]⟩
    have hδ' : ∀ i j : N.R, (Fintype.card N.R : ℝ) * κ'.k i ≤ exp δ * κ'.k j := by
      intro i j
      have hi : κ'.k i ≤ 2 * κ.k i := by
        simp only [κ']; split_ifs <;> linarith [κ.positive i]
      have hj : κ.k j ≤ κ'.k j := by
        simp only [κ']; split_ifs <;> linarith [κ.positive j]
      have h1 : (Fintype.card N.R : ℝ) * κ'.k i ≤ 2 * (Fintype.card N.R : ℝ) * κ.k i := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card N.R)]
      have h2 : exp δ * κ.k j ≤ exp δ * κ'.k j :=
        mul_le_mul_of_nonneg_left hj (exp_pos δ).le
      linarith [hδ i j]
    have hnn := N.dot_massActionField_nonneg_of_weaklyReversible κ' hwr hx a δ hδ' hvalid
    have hdiff : ∑ s, a s * N.massActionVectorField κ x s -
        ∑ s, a s * N.massActionVectorField κ' x s =
        -(κ.k r₀ * ((N.reaction r₀).source.massActionMonomial x *
          ∑ s, a s * N.reactionVector r₀ s)) := by
      rw [hexp κ, hexp κ', ← sum_sub_distrib,
        Finset.sum_eq_single r₀ (fun r _ hr => by simp [κ', hr]) (fun h => absurd (mem_univ r₀) h)]
      simp only [κ', ↓reduceIte]
      ring
    have hpos_term : 0 < -(κ.k r₀ * ((N.reaction r₀).source.massActionMonomial x *
        ∑ s, a s * N.reactionVector r₀ s)) := by
      have : κ.k r₀ * ((N.reaction r₀).source.massActionMonomial x *
          ∑ s, a s * N.reactionVector r₀ s) < 0 :=
        mul_neg_of_pos_of_neg hkr₀_pos (mul_neg_of_pos_of_neg hmono_pos hlt)
      linarith
    linarith
  · -- Halve the rate of `r₀`: ratio increases by at most 2, and `F_κ - F_{κ'} > 0`.
    let κ' : N.RateConstants :=
      ⟨fun r => if r = r₀ then κ.k r / 2 else κ.k r,
       fun r => by split_ifs <;> linarith [κ.positive r]⟩
    have hδ' : ∀ i j : N.R, (Fintype.card N.R : ℝ) * κ'.k i ≤ exp δ * κ'.k j := by
      intro i j
      have hi : κ'.k i ≤ κ.k i := by
        simp only [κ']; split_ifs <;> linarith [κ.positive i]
      have hj : κ.k j / 2 ≤ κ'.k j := by
        simp only [κ']; split_ifs <;> linarith [κ.positive j]
      have h1 : (Fintype.card N.R : ℝ) * κ'.k i ≤ (Fintype.card N.R : ℝ) * κ.k i :=
        mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
      have h2 : exp δ * (κ.k j / 2) ≤ exp δ * κ'.k j :=
        mul_le_mul_of_nonneg_left hj (exp_pos δ).le
      linarith [hδ i j]
    have hnn := N.dot_massActionField_nonneg_of_weaklyReversible κ' hwr hx a δ hδ' hvalid
    have hdiff : ∑ s, a s * N.massActionVectorField κ x s -
        ∑ s, a s * N.massActionVectorField κ' x s =
        (κ.k r₀ / 2) * ((N.reaction r₀).source.massActionMonomial x *
          ∑ s, a s * N.reactionVector r₀ s) := by
      rw [hexp κ, hexp κ', ← sum_sub_distrib,
        Finset.sum_eq_single r₀ (fun r _ hr => by simp [κ', hr]) (fun h => absurd (mem_univ r₀) h)]
      simp only [κ', ↓reduceIte]
      ring
    have hpos_term : 0 < (κ.k r₀ / 2) * ((N.reaction r₀).source.massActionMonomial x *
        ∑ s, a s * N.reactionVector r₀ s) :=
      mul_pos (by linarith) (mul_pos hmono_pos hgt)
    linarith

set_option maxHeartbeats 4000000 in
/-- **Unconditional classwise uniform permanence for all weakly reversible mass-action systems
(with time-varying rates in `[ρ, 1/ρ]` and a compact convex absorbing set `K`).** -/
theorem weaklyReversible_permanent_varK_convex (N : Network S) [Nonempty S]
    (hwr : N.WeaklyReversible) {ρ : ℝ} (hρ : 0 < ρ)
    (xref : Concentration S) (hxref : xref.Positive) :
    ∃ K : Set (Concentration S), IsCompact K ∧ Convex ℝ K ∧
      K ⊆ N.positiveCompatibilityClass xref ∧
      ∀ κ : ℝ → N.RateConstants, (∀ t r, ρ ≤ (κ t).k r ∧ (κ t).k r ≤ 1 / ρ) →
      ∀ x₀ ∈ N.positiveCompatibilityClass xref, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField (κ t) (Γ t)) t) →
        ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → Γ t ∈ K := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card S = n := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by rw [← hn]; exact Fintype.card_pos
  obtain e : S ≃ Fin n := Fintype.equivFinOfCardEq hn
  -- Complex differences, closed under permutations
  let D : Complex S × Complex S → Fin n → ℝ :=
    fun p q => ((p.1 (e.symm q) : ℝ) - p.2 (e.symm q))
  let H : Finset (Fin n → ℝ) :=
    (Finset.univ : Finset (Equiv.Perm (Fin n))).biUnion
      fun σ => (N.complexes ×ˢ N.complexes).image fun p => D p ∘ σ
  have hsym : ∀ h ∈ H, ∀ σ' : Equiv.Perm (Fin n), h ∘ σ' ∈ H := by
    intro h hh σ'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image] at hh ⊢
    obtain ⟨σ, p, hp, rfl⟩ := hh
    exact ⟨σ * σ', p, hp, by funext q; simp⟩
  have hDmem : ∀ c ∈ N.complexes, ∀ c' ∈ N.complexes, D (c, c') ∈ H := by
    intro c hc c' hc'
    simp only [H, mem_biUnion, mem_univ, true_and, mem_image]
    exact ⟨1, (c, c'), mem_product.mpr ⟨hc, hc'⟩, by funext q; simp⟩
  have htr : ∀ (a x : S → ℝ), fdot (a ∘ e.symm) (x ∘ e.symm) = ∑ s, a s * x s := by
    intro a x
    unfold fdot
    exact Equiv.sum_comp e.symm (fun s => a s * x s)
  have htrlog : ∀ (h : Fin n → ℝ) (x : S → ℝ),
      ∑ q, h q * log (x (e.symm q)) = ∑ s, h (e s) * log (x s) := by
    intro h x
    rw [← Equiv.sum_comp e (fun q => h q * log (x (e.symm q)))]
    simp
  -- Uniform slack `δ` for all rate vectors in `[ρ, 1/ρ]` (with factor 2 for strict drift)
  set δ : ℝ := 2 * (Fintype.card N.R : ℝ) / ρ ^ 2 with hδdef
  have hδ2 : ∀ (κt : N.RateConstants),
      (∀ r : N.R, ρ ≤ κt.k r ∧ κt.k r ≤ 1 / ρ) →
      ∀ i j : N.R, 2 * (Fintype.card N.R : ℝ) * κt.k i ≤ exp δ * κt.k j := by
    intro κt hκt i j
    have hR : (0 : ℝ) ≤ 2 * (Fintype.card N.R : ℝ) := by positivity
    have hki : κt.k i ≤ 1 / ρ := (hκt i).2
    have hkj : ρ ≤ κt.k j := (hκt j).1
    have hδle : δ ≤ exp δ := by linarith [add_one_le_exp δ]
    have h1 : 2 * (Fintype.card N.R : ℝ) * κt.k i ≤ 2 * (Fintype.card N.R : ℝ) * (1 / ρ) :=
      mul_le_mul_of_nonneg_left hki hR
    have h2 : 2 * (Fintype.card N.R : ℝ) * (1 / ρ) = δ * ρ := by rw [hδdef]; field_simp
    have h3 : δ * ρ ≤ exp δ * κt.k j :=
      mul_le_mul hδle hkj hρ.le (exp_pos δ).le
    linarith
  have hδ1 : ∀ (κt : N.RateConstants),
      (∀ r : N.R, ρ ≤ κt.k r ∧ κt.k r ≤ 1 / ρ) →
      ∀ i j : N.R, (Fintype.card N.R : ℝ) * κt.k i ≤ exp δ * κt.k j := by
    intro κt hκt i j
    have h1 := hδ2 κt hκt i j
    have h2 : 0 ≤ (Fintype.card N.R : ℝ) * κt.k i :=
      mul_nonneg (Nat.cast_nonneg _) (κt.positive i).le
    linarith
  -- Monotone continuous 1-parameter family of compact polyhedral trapping regions
  obtain ⟨ι, hFι, hNι, a, bf, Λ_min, hΛ_min2, hbf_anti, hbf_cont, hbf_strict, hslice⟩ :=
    exists_compact_wr_family hn1 H hsym δ
  haveI : Fintype ι := hFι
  haveI : Nonempty ι := hNι
  -- Outward normals `nrm i = -a i` and outward offsets `c i Λ = -bf Λ i`
  let nrm : ι → Fin n → ℝ := fun i => -a i
  let nS : ι → S → ℝ := fun i s => nrm i (e s)
  have hdotS : ∀ i (x : S → ℝ), fdot (nrm i) (x ∘ e.symm) = ∑ s, nS i s * x s := by
    intro i x
    have : nrm i = nS i ∘ e.symm := by funext q; simp [nS]
    rw [this, htr]
  have hfdneg : ∀ (i : ι) (y : Fin n → ℝ), fdot (-a i) y = -fdot (a i) y := by
    intro i y; simp [fdot, sum_neg_distrib]
  -- Field sign on active facets (both nonneg and strict for non-orthogonal normals)
  have hfield : ∀ (κt : N.RateConstants), (∀ r, ρ ≤ κt.k r ∧ κt.k r ≤ 1 / ρ) →
      ∀ (i : ι) (x : Concentration S), x.Positive →
      (∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log (x (e.symm q))) →
      ∑ s, nS i s * N.massActionVectorField κt x s ≤ 0 ∧
      ((∃ r, ∑ s, nS i s * N.reactionVector r s ≠ 0) →
        ∑ s, nS i s * N.massActionVectorField κt x s < 0) := by
    intro κt hκb i x hx hv
    have hvalid : ∀ c₁ ∈ N.complexes, ∀ c₂ ∈ N.complexes,
        ∑ s, (-nS i s) * ((c₁ s : ℝ) - c₂ s) < 0 →
        δ ≤ ∑ s, ((c₁ s : ℝ) - c₂ s) * log (x s) := by
      intro c₁ hc₁ c₂ hc₂ hneg
      have hmem := hDmem c₁ hc₁ c₂ hc₂
      have hdot : fdot (a i) (D (c₁, c₂)) = ∑ s, (-nS i s) * ((c₁ s : ℝ) - c₂ s) := by
        have h1 : fdot (nrm i) (D (c₁, c₂)) = ∑ s, nS i s * ((c₁ s : ℝ) - c₂ s) := by
          have : D (c₁, c₂) = (fun s => ((c₁ s : ℝ) - c₂ s)) ∘ e.symm := rfl
          rw [this, hdotS]
        have h2 : fdot (nrm i) (D (c₁, c₂)) = -fdot (a i) (D (c₁, c₂)) := hfdneg i _
        have h3 : ∑ s, (-nS i s) * ((c₁ s : ℝ) - c₂ s) =
            -∑ s, nS i s * ((c₁ s : ℝ) - c₂ s) := by
          rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
        linarith
      have := hv (D (c₁, c₂)) hmem (by rw [hdot]; exact hneg)
      rw [htrlog] at this
      simpa [D] using this
    have hneg_sum : ∑ s, (-nS i s) * N.massActionVectorField κt x s =
        -∑ s, nS i s * N.massActionVectorField κt x s := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
    constructor
    · have := N.dot_massActionField_nonneg_of_weaklyReversible κt hwr hx (fun s => -nS i s) δ
        (hδ1 κt hκb) hvalid
      linarith
    · rintro ⟨r, hr⟩
      have := N.dot_massActionField_pos_of_weaklyReversible κt hwr hx (fun s => -nS i s) δ
        (hδ2 κt hκb) hvalid ⟨r, by
          have : ∑ s, (-nS i s) * N.reactionVector r s = -∑ s, nS i s * N.reactionVector r s := by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun s _ => by ring
          rw [this]; exact neg_ne_zero.mpr hr⟩
      linarith
  -- Extremal rate vectors of the band, face by face
  let κs : ι → N.RateConstants := fun i =>
    ⟨fun r => if 0 ≤ ∑ s, nS i s * N.reactionVector r s then 1 / ρ else ρ,
     fun r => by split_ifs <;> positivity⟩
  have hκsb : ρ ≤ 1 → ∀ i r, ρ ≤ (κs i).k r ∧ (κs i).k r ≤ 1 / ρ := by
    intro hρ1 i r
    have h1 : ρ ≤ 1 / ρ := by rw [le_div_iff₀ hρ]; nlinarith
    simp only [κs]
    split_ifs
    · exact ⟨h1, le_rfl⟩
    · exact ⟨le_rfl, h1⟩
  have hdom : ∀ (κt : N.RateConstants), (∀ r, ρ ≤ κt.k r ∧ κt.k r ≤ 1 / ρ) →
      ∀ i (x : Concentration S), (∀ s, 0 ≤ x s) →
      ∑ s, nS i s * N.massActionVectorField κt x s ≤
        ∑ s, nS i s * N.massActionVectorField (κs i) x s := by
    intro κt hκb i x hx
    have hexp : ∀ κ' : N.RateConstants, ∑ s, nS i s * N.massActionVectorField κ' x s =
        ∑ r, κ'.k r * ((N.reaction r).source.massActionMonomial x *
          ∑ s, nS i s * N.reactionVector r s) := by
      intro κ'
      simp only [massActionVectorField_apply, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun r _ => ?_
      simp only [massActionRate]
      refine sum_congr rfl fun s _ => ?_
      ring
    rw [hexp, hexp]
    refine sum_le_sum fun r _ => ?_
    have hmono : 0 ≤ (N.reaction r).source.massActionMonomial x :=
      Complex.massActionMonomial_nonneg hx _
    simp only [κs]
    split_ifs with hd
    · exact mul_le_mul_of_nonneg_right (hκb r).2 (mul_nonneg hmono hd)
    · push Not at hd
      have : (N.reaction r).source.massActionMonomial x * ∑ s, nS i s * N.reactionVector r s ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hmono hd.le
      nlinarith [(hκb r).1]
  let Dm : ι → Concentration S → ℝ :=
    fun i x => ∑ s, nS i s * N.massActionVectorField (κs i) x s
  have hDmc : ∀ i, Continuous (Dm i) := fun i =>
    continuous_finsetSum _ fun s _ => continuous_const.mul
      ((continuous_apply s).comp (N.continuous_massActionVectorField (κs i)))
  -- Region functionals `G i x = ∑ s, nS i s * x s = -fdot (a i) (x ∘ e.symm)`
  let G : ι → Concentration S → ℝ := fun i x => ∑ s, nS i s * x s
  have hGa : ∀ i (x : Concentration S), G i x = -fdot (a i) (x ∘ e.symm) := by
    intro i x
    have h1 : G i x = fdot (nrm i) (x ∘ e.symm) := (hdotS i x).symm
    rw [h1]
    exact hfdneg i _
  have hperp : ∀ i, (∀ r, ∑ s, nS i s * N.reactionVector r s = 0) →
      ∀ x, N.StoichCompatible xref x → G i x = G i xref := by
    intro i hi x hx
    have hw : nS i ∈ orthSum N.stoichSubspace := by
      unfold stoichSubspace
      refine mem_orthSum_span ?_
      rintro g ⟨r, rfl⟩
      exact hi r
    have h0 := (mem_orthSum.mp hw) _ hx
    have : ∑ s, nS i s * (x - xref) s = G i x - G i xref := by
      simp only [G, Pi.sub_apply, mul_sub, sum_sub_distrib]
    linarith
  -- Choose class scale `Λ_s` strictly containing `xref`, and target scale `Λ_t = Λ_s + 1`
  obtain ⟨Λ_s, hΛ_s_min, hΛ_s_strict⟩ := hbf_strict (xref ∘ e.symm) (fun q => hxref _)
  have hxref_strict : ∀ i, bf Λ_s i < fdot (a i) (xref ∘ e.symm) := hΛ_s_strict Λ_s le_rfl
  set Λ_t : ℝ := Λ_s + 1 with hΛ_t_def
  have hΛ_t_min : Λ_min ≤ Λ_t := by linarith
  obtain ⟨_, η_t, _, hη_t_pos, _, hbox_t, _, _⟩ := hslice Λ_t hΛ_t_min
  -- Define the classwise compact convex absorbing set `K`
  let K : Set (Concentration S) :=
    {x | (∀ i, bf Λ_t i ≤ fdot (a i) (x ∘ e.symm)) ∧ N.StoichCompatible xref x}
  have hfdc : ∀ i, Continuous fun x : Concentration S => fdot (a i) (x ∘ e.symm) := fun i =>
    continuous_finsetSum _ fun q _ => continuous_const.mul (continuous_apply _)
  have hcompat_closed : IsClosed {x : Concentration S | N.StoichCompatible xref x} := by
    have hc : IsClosed (N.stoichSubspace : Set (S → ℝ)) := Submodule.closed_of_finiteDimensional _
    exact hc.preimage (continuous_id.sub continuous_const)
  have hKclosed : IsClosed K := by
    have h2 : IsClosed {x : Concentration S | ∀ i, bf Λ_t i ≤ fdot (a i) (x ∘ e.symm)} := by
      have : {x : Concentration S | ∀ i, bf Λ_t i ≤ fdot (a i) (x ∘ e.symm)} =
          ⋂ i, {x | bf Λ_t i ≤ fdot (a i) (x ∘ e.symm)} := by ext; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (hfdc i)
    exact h2.inter hcompat_closed
  have hKbox : ∀ x ∈ K, ∀ s, η_t ≤ x s ∧ x s ≤ Λ_t := by
    intro x hx s
    have := hbox_t (x ∘ e.symm) hx.1 (e s)
    simpa using this
  have hKcpt : IsCompact K := by
    refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ =>
      isCompact_Icc (a := η_t) (b := Λ_t)) hKclosed ?_
    intro x hx s _
    exact hKbox x hx s
  have hKconv : Convex ℝ K := by
    intro x hx y hy u v hu hv huv
    refine ⟨fun i => ?_, ?_⟩
    · have hlin : fdot (a i) ((u • x + v • y) ∘ e.symm) =
          u * fdot (a i) (x ∘ e.symm) + v * fdot (a i) (y ∘ e.symm) := by
        simp only [fdot, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          mul_add, sum_add_distrib, mul_sum]
        congr 1 <;> (refine sum_congr rfl fun q _ => by ring)
      rw [hlin]
      have h1 := mul_le_mul_of_nonneg_left (hx.1 i) hu
      have h2 := mul_le_mul_of_nonneg_left (hy.1 i) hv
      calc bf Λ_t i = (u + v) * bf Λ_t i := by rw [huv, one_mul]
        _ = u * bf Λ_t i + v * bf Λ_t i := add_mul u v (bf Λ_t i)
        _ ≤ u * fdot (a i) (x ∘ e.symm) + v * fdot (a i) (y ∘ e.symm) := add_le_add h1 h2
    · change (u • x + v • y) - xref ∈ N.stoichSubspace
      have hsub : (u • x + v • y) - xref = u • (x - xref) + v • (y - xref) := by
        ext s; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination xref s * huv
      rw [hsub]
      exact N.stoichSubspace.add_mem (N.stoichSubspace.smul_mem u hx.2)
        (N.stoichSubspace.smul_mem v hy.2)
  have hKclass : K ⊆ N.positiveCompatibilityClass xref := fun x hx =>
    ⟨hx.2, fun s => lt_of_lt_of_le hη_t_pos (hKbox x hx s).1⟩
  refine ⟨K, hKcpt, hKconv, hKclass, fun κ hκ x₀ hx₀ Γ hΓ0 hΓd => ?_⟩
  obtain ⟨hx₀c, hx₀p⟩ := hx₀
  -- Per-trajectory compact confinement via `weaklyReversible_confined_varK_uniform`
  obtain ⟨η₀, M₀, hη₀, hη₀M₀, hconf⟩ := N.weaklyReversible_confined_varK_uniform hwr hρ hx₀p
  let A : Set (Concentration S) :=
    (Set.univ.pi fun _ : S => Set.Icc η₀ M₀) ∩ {x | N.StoichCompatible xref x}
  have hAcpt : IsCompact A :=
    (isCompact_univ_pi fun _ => isCompact_Icc).inter_right hcompat_closed
  have hApos : ∀ x ∈ A, x.Positive := fun x hx s =>
    lt_of_lt_of_le hη₀ (hx.1 s (Set.mem_univ s)).1
  have htrajγ : ∀ t : ℝ, 0 ≤ t → Γ t ∈ A := fun t ht => by
    refine ⟨fun s _ => hconf κ Γ (fun τ _ => hκ τ) hΓ0 hΓd t ht s, ?_⟩
    have : N.StoichCompatible (Γ 0) (Γ t) :=
      N.sub_mem_stoichSubspace_of_solution_varK κ ht fun τ hτ => hΓd τ hτ.1
    rw [hΓ0] at this
    exact hx₀c.trans this
  have hρ1 : (∃ r : N.R, True) → ρ ≤ 1 := by
    rintro ⟨r, -⟩
    have h := hκ 0 r
    have h1 : ρ ≤ 1 / ρ := le_trans h.1 h.2
    rw [le_div_iff₀ hρ] at h1
    nlinarith
  have hvD : ∀ t : ℝ, 0 ≤ t → ∀ i,
      ∑ s, nS i s * N.massActionVectorField (κ t) (Γ t) s ≤ Dm i (Γ t) := fun t ht i =>
    hdom (κ t) (hκ t) i (Γ t) fun s => (hApos _ (htrajγ t ht) s).le
  -- Choose start scale `Λ_x > Λ_t` containing `x₀`
  obtain ⟨Λ_x₀, hΛ_x₀_min, hΛ_x₀_strict⟩ := hbf_strict (x₀ ∘ e.symm) (fun q => hx₀p _)
  set Λ_x : ℝ := max Λ_x₀ (Λ_t + 1) with hΛ_x_def
  have hΛ_x_min : Λ_min ≤ Λ_x := le_trans hΛ_x₀_min (le_max_left _ _)
  have hΛ_t_lt_x : Λ_t < Λ_x := by
    have : Λ_t + 1 ≤ Λ_x := le_max_right _ _
    linarith
  have hΛ_s_lt_x : Λ_s < Λ_x := by linarith
  have hx₀_in_x : ∀ i, bf Λ_x i ≤ fdot (a i) (x₀ ∘ e.symm) := fun i =>
    (hΛ_x₀_strict Λ_x (le_max_left _ _) i).le
  -- Outward offset family `c i Λ = -bf Λ i`
  let c : ι → ℝ → ℝ := fun i Λ => -bf Λ i
  -- Start region `P(Λ_x)` is forward-invariant via `stays_of_band_vel`
  obtain ⟨R_x, _, hR_x_pos, _, _, _, _, hval_x⟩ := hslice Λ_x hΛ_x_min
  have hhi : ∀ τ : ℝ, 0 ≤ τ → ∀ i, G i (Γ τ) ≤ c i Λ_x := by
    have hst := stays_of_band_vel (fun τ => N.massActionVectorField (κ τ) (Γ τ)) nS
      (fun i => c i Λ_x) hR_x_pos Γ hΓd
      (by
        intro i
        have h1 := hx₀_in_x i
        have h2 : G i (Γ 0) = -fdot (a i) (x₀ ∘ e.symm) := by rw [hGa, hΓ0]
        show G i (Γ 0) ≤ c i Λ_x
        rw [h2]; simp only [c]; linarith)
      (by
        intro τ hτ σ hσ0 hσ hall i hact
        have hxfac : ∀ i', bf Λ_x i' - σ ≤ fdot (a i') (Γ τ ∘ e.symm) := fun i' => by
          have := hall i'; change G i' (Γ τ) ≤ c i' Λ_x + σ at this
          rw [hGa] at this; simp only [c] at this; linarith
        have hact' : fdot (a i) (Γ τ ∘ e.symm) = bf Λ_x i - σ := by
          have := hact; change G i (Γ τ) = c i Λ_x + σ at this
          rw [hGa] at this; simp only [c] at this; linarith
        have hv : ∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log ((Γ τ ∘ e.symm) q) :=
          hval_x σ hσ0 hσ (Γ τ ∘ e.symm) hxfac i hact'
        exact (hfield (κ τ) (hκ τ) i (Γ τ) (hApos _ (htrajγ τ hτ)) hv).1)
    intro τ hτ i
    exact hst τ hτ i
  -- Apply `eventually_mem_of_monotone_family_vel` on `[Λ_s, Λ_x]`
  have hstage := eventually_mem_of_monotone_family_vel
    (fun τ => N.massActionVectorField (κ τ) (Γ τ)) Dm hDmc nS c hΛ_s_lt_x
    (fun i => (hbf_cont i).neg.mono fun l hl => le_trans hΛ_s_min hl.1)
    (fun i l₁ hl₁ l₂ hl₂ h12 => by
      simp only [c, neg_le_neg_iff]
      exact hbf_anti i (le_trans hΛ_s_min hl₁.1) (le_trans hΛ_s_min hl₂.1) h12)
    Γ hΓd hvD A hAcpt htrajγ
    ⟨0, le_rfl, fun τ hτ i => hhi τ hτ i⟩
    (by
      intro l hl p hpA hpR i hi
      have hl_min : Λ_min ≤ l := le_trans hΛ_s_min hl.1.le
      obtain ⟨R_l, _, hR_l_pos, _, _, _, _, hval_l⟩ := hslice l hl_min
      have hxfac : ∀ i', bf l i' - 0 ≤ fdot (a i') (p ∘ e.symm) := fun i' => by
        have := hpR i'; change G i' p ≤ c i' l at this
        rw [hGa] at this; simp only [c] at this; linarith
      have hact' : fdot (a i) (p ∘ e.symm) = bf l i - 0 := by
        have := hi; change G i p = c i l at this
        rw [hGa] at this; simp only [c] at this; linarith
      have hv : ∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log ((p ∘ e.symm) q) :=
        hval_l 0 le_rfl hR_l_pos.le (p ∘ e.symm) hxfac i hact'
      have hne : ∃ r, ∑ s, nS i s * N.reactionVector r s ≠ 0 := by
        by_contra hcon
        push Not at hcon
        have h1 := hperp i hcon p hpA.2
        have h2 := hxref_strict i
        have h3 : bf l i ≤ bf Λ_s i := hbf_anti i hΛ_s_min hl_min hl.1.le
        have h4 : G i p = -bf l i := by simpa [c] using hi
        rw [h1, hGa] at h4
        linarith
      obtain ⟨r, hr⟩ := hne
      exact (hfield (κs i) (hκsb (hρ1 ⟨r, trivial⟩) i) i p (hApos p hpA) hv).2 ⟨r, hr⟩)
  obtain ⟨T, hT0, hT⟩ := hstage Λ_t ⟨by linarith, hΛ_t_lt_x.le⟩
  refine ⟨T, hT0, fun t ht => ⟨fun i => ?_, (htrajγ t (le_trans hT0 ht)).2⟩⟩
  have h1 := hT t ht i
  have h2 := hGa i (Γ t)
  simp only [c] at h1
  change G i (Γ t) ≤ -bf Λ_t i at h1
  linarith

/-- **Unconditional classwise uniform permanence for all weakly reversible mass-action systems
(with time-varying rates in `[ρ, 1/ρ]`).** -/
theorem weaklyReversible_permanent_varK (N : Network S) [Nonempty S]
    (hwr : N.WeaklyReversible) {ρ : ℝ} (hρ : 0 < ρ)
    (xref : Concentration S) (hxref : xref.Positive) :
    ∃ K : Set (Concentration S), IsCompact K ∧ K ⊆ N.positiveCompatibilityClass xref ∧
      ∀ κ : ℝ → N.RateConstants, (∀ t r, ρ ≤ (κ t).k r ∧ (κ t).k r ≤ 1 / ρ) →
      ∀ x₀ ∈ N.positiveCompatibilityClass xref, ∀ Γ : ℝ → Concentration S, Γ 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt Γ (N.massActionVectorField (κ t) (Γ t)) t) →
        ∃ T : ℝ, 0 ≤ T ∧ ∀ t : ℝ, T ≤ t → Γ t ∈ K := by
  obtain ⟨K, hK, _, hKsub, hab⟩ := N.weaklyReversible_permanent_varK_convex hwr hρ xref hxref
  exact ⟨K, hK, hKsub, hab⟩

/-- **Unconditional classwise uniform permanence for all weakly reversible mass-action systems**
(fixed positive rates, `GenuinePermanentForRates`). -/
theorem weaklyReversible_genuinePermanent (N : Network S) [Nonempty S]
    (hwr : N.WeaklyReversible) (κ : N.RateConstants) :
    N.GenuinePermanentForRates κ := by
  intro xref hxref
  obtain ⟨ρ, hρ, hb⟩ := N.exists_rate_bounds κ
  obtain ⟨K, hK, hKs, hab⟩ := N.weaklyReversible_permanent_varK hwr hρ xref hxref
  exact ⟨K, hK, hKs, fun x₀ hx₀ Γ hΓ0 hΓd =>
    hab (fun _ => κ) (fun _ r => hb r) x₀ hx₀ Γ hΓ0 hΓd⟩

end Network
end CRNT
