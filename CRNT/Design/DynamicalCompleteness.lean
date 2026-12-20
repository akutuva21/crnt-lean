import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.CStarAlgebra.ContinuousMap

/-!
# Dual certificates for long-run outputs

On a compact space, a lower bound on the mean of every weakly stationary
probability is equivalent to pointwise lower certificates with arbitrarily
small slack. Use the result twice for a setpoint. The two tests can differ.
Stationarity here is relative to the specified test space.
-/

noncomputable section
open MeasureTheory
open scoped CompactlySupported
namespace CRNT.Dynamical
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

def Stationary (D : Submodule ℝ C(K, ℝ)) (μ : Measure K) : Prop :=
  ∀ d ∈ D, ∫ x, d x ∂μ = 0

def Lower (D : Submodule ℝ C(K, ℝ)) (h : C(K, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, ∀ x, d x ≤ h x + ε

private theorem represent (L : C(K, ℝ) →L[ℝ] ℝ) (hp : ∀ g, 0 ≤ g → 0 ≤ L g)
    (h1 : 0 < L 1) :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ ∀ f : C(K, ℝ), ∫ x, f x ∂μ = L f / L 1 := by
  let Λ : C_c(K, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := fun f => L f.toContinuousMap / L 1
      map_add' := fun f g => by
        change L (f.toContinuousMap + g.toContinuousMap) / _ = _
        rw [map_add, add_div]
      map_smul' := fun c f => by
        change L (c • f.toContinuousMap) / _ = c * _
        rw [map_smul, smul_eq_mul, mul_div_assoc]
      monotone' := fun f g h => div_le_div_of_nonneg_right
        (sub_nonneg.mp (by rw [← map_sub]; exact hp _ (fun x => sub_nonneg.mpr (h x)))) h1.le }
  let μ := RealRMK.rieszMeasure Λ
  have he : ∀ f : C(K, ℝ), ∫ x, f x ∂μ = L f / L 1 := fun f =>
    RealRMK.integral_rieszMeasure Λ ⟨f, HasCompactSupport.of_compactSpace _⟩
  refine ⟨μ, isProbabilityMeasure_iff.mpr ((ENNReal.toReal_eq_one_iff _).mp ?_), he⟩
  simpa [integral_const, Measure.real, div_self h1.ne'] using he 1

private theorem nonneg_of_all_nsmul {a b : ℝ} (h : ∀ n : ℕ, b ≤ n • a) : 0 ≤ a := by
  by_contra! ha
  obtain ⟨n, hn⟩ := exists_lt_nsmul (neg_pos.mpr ha) (-b)
  rw [smul_neg] at hn
  exact (not_lt_of_ge (h n)) (neg_lt_neg_iff.mp hn)

theorem lower_iff (D : Submodule ℝ C(K, ℝ)) (h : C(K, ℝ)) :
    Lower D h ↔ ∀ μ : Measure K, IsProbabilityMeasure μ → Stationary D μ →
      0 ≤ ∫ x, h x ∂μ := by
  constructor
  · intro hc μ hμ hs
    by_contra! hn
    obtain ⟨d, hd, he⟩ := hc _ (show 0 < -(∫ x, h x ∂μ) / 2 by linarith)
    have hi := integral_mono (μ := μ) (d.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
      ((h.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).add (integrable_const _)) he
    simp only [Pi.add_apply] at hi
    rw [hs d hd, integral_add (h.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)) (integrable_const _)] at hi
    simp at hi
    linarith
  intro hm ε hε
  by_contra hn
  let U : Set C(K, ℝ) := {f | ∃ δ : ℝ, 0 < δ ∧ ∀ x, f x + δ ≤ h x + ε}
  have ho : IsOpen U := by
    refine Metric.isOpen_iff.mpr ?_
    rintro f ⟨δ, hδ, hf⟩
    refine ⟨δ/2, by positivity, fun g hg => ⟨δ/2, by positivity, fun x => ?_⟩⟩
    have hd := (ContinuousMap.dist_apply_le_dist (f := g) (g := f) x).trans_lt
      (Metric.mem_ball.mp hg)
    rw [Real.dist_eq] at hd
    linarith [(abs_lt.mp hd).2, hf x]
  have hc : Convex ℝ U := by
    rintro f ⟨δ, hδ, hf⟩ g ⟨γ, hγ, hg⟩ a b ha hb hab
    refine ⟨min δ γ, lt_min hδ hγ, fun x => ?_⟩
    change a * f x + b * g x + _ ≤ _
    have hf' : f x + min δ γ ≤ h x + ε := by linarith [min_le_left δ γ, hf x]
    have hg' : g x + min δ γ ≤ h x + ε := by linarith [min_le_right δ γ, hg x]
    nlinarith [mul_le_mul_of_nonneg_left hf' ha, mul_le_mul_of_nonneg_left hg' hb,
      congrArg (fun r => r * (h x + ε - min δ γ)) hab]
  have hdis : Disjoint U (D : Set C(K, ℝ)) := by
    intro _ hu hd f hf
    obtain ⟨δ, hδ, hfd⟩ := hu hf
    exact hn ⟨f, hd hf, fun x => by linarith [hfd x]⟩
  obtain ⟨L, u, hU, hD⟩ := geometric_hahn_banach_open hc ho D.convex hdis
  have hu : u ≤ 0 := by simpa using hD 0 D.zero_mem
  have hz : ∀ d ∈ D, L d = 0 := by
    have hn' : ∀ d ∈ D, 0 ≤ L d := fun d hd =>
      nonneg_of_all_nsmul (b := u) fun n => by
        rw [← map_nsmul]; exact hD _ (D.toAddSubmonoid.nsmul_mem hd n)
    intro d hd
    exact le_antisymm (neg_nonneg.mp (by rw [← map_neg]; exact hn' _ (D.neg_mem hd))) (hn' d hd)
  let f := h + (ε/2) • (1 : C(K, ℝ))
  have hf : ∀ x, f x + ε/2 ≤ h x + ε := fun x => by simp [f]; linarith
  have hneg := (hU f ⟨_, half_pos hε, hf⟩).trans_le hu
  have hp : ∀ g, 0 ≤ g → 0 ≤ L g := by
    intro g hg
    apply nonneg_of_all_nsmul (b := L f)
    intro n
    have hi := (hU (f - n • g) ⟨_, half_pos hε, fun x => by
      exact (add_le_add_left (sub_le_self _ (show 0 ≤ (n • g) x from
        nsmul_nonneg (show 0 ≤ g x from hg x) n)) _).trans (hf x)⟩).trans_le hu
    rw [map_sub, map_nsmul] at hi
    linarith
  have h1 : 0 < L 1 := by
    have hb : 0 ≤ f + ‖f‖ • (1 : C(K, ℝ)) := fun x => by
      change 0 ≤ f x + ‖f‖ * 1
      linarith [(abs_le.mp (show |f x| ≤ ‖f‖ by simpa using f.norm_coe_le_norm x)).1]
    have hi := hp _ hb
    rw [map_add, map_smul, smul_eq_mul] at hi
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos (norm_nonneg f) hh]
  obtain ⟨μ, hμ, he⟩ := represent L hp h1
  have hi := hm μ hμ (fun d hd => by rw [he, hz d hd, zero_div])
  rw [he, le_div_iff₀ h1] at hi
  simp only [f, map_add, map_smul, smul_eq_mul] at hneg
  nlinarith

theorem setpoint_iff (D : Submodule ℝ C(K, ℝ)) (h : C(K, ℝ)) :
    Lower D h ∧ Lower D (-h) ↔ ∀ μ : Measure K, IsProbabilityMeasure μ → Stationary D μ →
      ∫ x, h x ∂μ = 0 := by
  rw [lower_iff, lower_iff]
  simp only [ContinuousMap.neg_apply, integral_neg, neg_nonneg]
  exact ⟨fun ⟨a,b⟩ μ p s => le_antisymm (b μ p s) (a μ p s),
    fun e => ⟨fun μ p s => (e μ p s).ge, fun μ p s => (e μ p s).le⟩⟩

end CRNT.Dynamical
