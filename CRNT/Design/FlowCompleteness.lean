import CRNT.Design.DynamicalCompleteness
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Completeness for actual invariant probabilities of a compact semiflow

Mean zero under every invariant probability, uniformly vanishing continuous
time averages, and uniform approximation by finite sums of time differences
are equivalent. Only forward times enter the semantics. A semiflow on
nonnegative times can be extended to negative arguments by freezing at zero.
-/

noncomputable section
namespace CRNT.Dynamical
open MeasureTheory Set Filter
open scoped Topology
variable {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

structure Forward (K : Type*) [TopologicalSpace K] where
  run : C(ℝ × K, K)
  start : ∀ x, run (0,x) = x
  advance : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ x, run (s,run (t,x)) = run (t+s,x)

namespace Forward
variable (φ : Forward K)

def orbit (h : C(K, ℝ)) : C(ℝ, C(K, ℝ)) := (h.comp φ.run).curry

def differences : Submodule ℝ C(K, ℝ) :=
  Submodule.span ℝ {d | ∃ h : C(K, ℝ), ∃ t : ℝ, 0 ≤ t ∧ d = h - φ.orbit h t}

def UniformZero (h : C(K, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop, ∀ x,
    |(∫ t in (0:ℝ)..T, h (φ.run (t,x))) / T| ≤ ε

private theorem ci (h : C(K, ℝ)) (x : K) :
    Continuous fun t : ℝ => h (φ.run (t,x)) := by fun_prop

private theorem primitive (d : C(K, ℝ)) (hd : d ∈ φ.differences) :
    ∃ B : ℝ, ∀ T : ℝ, 0 ≤ T → ∀ x, |∫ t in (0:ℝ)..T, d (φ.run (t,x))| ≤ B := by
  induction hd using Submodule.span_induction with
  | zero => exact ⟨0,by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨A,ha⟩ := hf
    obtain ⟨B,hb⟩ := hg
    refine ⟨A+B, fun T ht x => ?_⟩
    simp only [ContinuousMap.add_apply, intervalIntegral.integral_add
      ((φ.ci f x).intervalIntegrable _ _) ((φ.ci g x).intervalIntegrable _ _)]
    exact (abs_add_le _ _).trans (add_le_add (ha T ht x) (hb T ht x))
  | smul a f _ hf =>
    obtain ⟨A,ha⟩ := hf
    refine ⟨|a| * A, fun T ht x => ?_⟩
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_const_mul, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (ha T ht x) (abs_nonneg _)
  | mem f hf =>
    obtain ⟨g,s,hs,rfl⟩ := hf
    refine ⟨‖g‖ * s + ‖g‖ * s, fun T ht x => ?_⟩
    let F := fun t : ℝ => g (φ.run (t,x))
    have hi : ∀ a b, IntervalIntegrable F volume a b := fun _ _ => (φ.ci g x).intervalIntegrable _ _
    have he : (∫ t in (0:ℝ)..T, (g - φ.orbit g s) (φ.run (t,x))) =
        (∫ t in (0:ℝ)..s, F t) - ∫ t in T..T+s, F t := by
      calc
        _ = ∫ t in (0:ℝ)..T, F t - F (t+s) := by
          apply intervalIntegral.integral_congr
          intro t hm
          rw [uIcc_of_le ht] at hm
          change F t - g (φ.run (s,φ.run (t,x))) = _
          rw [φ.advance s t hs hm.1]
        _ = _ := by
          have hj : Continuous (fun t => F (t+s)) := (φ.ci g x).comp (continuous_id.add continuous_const)
          rw [intervalIntegral.integral_sub (hi _ _) (hj.intervalIntegrable _ _),
            intervalIntegral.integral_comp_add_right,zero_add]
          linarith [intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s (T+s)),
            intervalIntegral.integral_add_adjacent_intervals (hi 0 T) (hi T (T+s))]
    rw [he]
    have hb : ∀ a : ℝ, |∫ t in a..a+s, F t| ≤ ‖g‖ * s := by
      intro a
      rw [← Real.norm_eq_abs]
      simpa [abs_of_nonneg hs] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := a) (b := a+s) (f := F) (C := ‖g‖) (fun t _ => g.norm_coe_le_norm _)
    exact (abs_sub _ _).trans (add_le_add (by simpa using hb 0) (hb T))

private theorem lower_average {h : C(K, ℝ)} (hl : Lower φ.differences h)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ T : ℝ in atTop, ∀ x,
      -ε ≤ (∫ t in (0:ℝ)..T, h (φ.run (t,x))) / T := by
  obtain ⟨d,hd,hb⟩ := hl _ (half_pos he)
  obtain ⟨B,hB⟩ := φ.primitive d hd
  have ht : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (half_pos he))]
    with T hT hsmall x
  change B/T < ε/2 at hsmall
  have hi := intervalIntegral.integral_mono_on (μ := volume) hT.le ((φ.ci d x).intervalIntegrable _ _)
    (((φ.ci h x).intervalIntegrable _ _).add (intervalIntegrable_const (c := ε/2)))
      (fun t _ => hb (φ.run (t,x)))
  simp only [intervalIntegral.integral_add ((φ.ci h x).intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,smul_eq_mul] at hi
  rw [le_div_iff₀ hT]
  linarith [(div_lt_iff₀ hT).mp hsmall,(abs_le.mp (hB T hT.le x)).1]

omit [T2Space K] in
theorem average_difference (h : C(K,ℝ)) {T : ℝ} (ht : 0 < T) :
    h - T⁻¹ • (∫ t in (0:ℝ)..T, φ.orbit h t) ∈ closure (φ.differences : Set C(K,ℝ)) := by
  let F := fun t => h - φ.orbit h t
  have hc : Continuous F := continuous_const.sub (φ.orbit h).continuous
  have hm := φ.differences.convex.set_average_mem_closure (μ := volume) (t := Ioc 0 T)
    (f := F) (by simp [Real.volume_Ioc,ht]) (by simp)
    ((ae_restrict_mem measurableSet_Ioc).mono fun t h' => Submodule.subset_span
      ⟨h,t,h'.1.le,rfl⟩) ((hc.intervalIntegrable 0 T).1)
  rw [setAverage_eq,Real.volume_real_Ioc,sub_zero,max_eq_left ht.le,
    ← intervalIntegral.integral_of_le ht.le] at hm
  unfold F at hm
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((φ.orbit h).continuous.intervalIntegrable _ _), intervalIntegral.integral_const,
    sub_zero,smul_sub,inv_smul_smul₀ ht.ne'] at hm
  exact hm

omit [T2Space K] in
theorem approximate {h : C(K, ℝ)} (hu : φ.UniformZero h) :
    h ∈ closure (φ.differences : Set C(K, ℝ)) := by
  refine isClosed_closure.mem_of_tendsto (f := fun T : ℝ =>
    h - T⁻¹ • (∫ t in (0:ℝ)..T, φ.orbit h t)) (b := atTop) ?_ ?_
  · suffices ht : Tendsto (fun T : ℝ => T⁻¹ • (∫ t in (0:ℝ)..T, φ.orbit h t)) atTop (𝓝 0) by
      simpa using (tendsto_const_nhds (x := h)).sub ht
    apply NormedAddGroup.tendsto_nhds_zero.mpr
    intro ε he
    filter_upwards [hu _ (half_pos he)] with T ht
    refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun x => ?_)
      (half_lt_self he)
    have hx := (ContinuousMap.evalCLM ℝ (M := ℝ) x).intervalIntegral_comp_comm
      ((φ.orbit h).continuous.intervalIntegrable (μ := volume) 0 T)
    change ‖T⁻¹ * (ContinuousMap.evalCLM ℝ x) (∫ t in (0:ℝ)..T, φ.orbit h t)‖ ≤ _
    rw [← hx, Real.norm_eq_abs, ← div_eq_inv_mul]
    exact ht x
  · filter_upwards [eventually_gt_atTop 0] with T ht
    exact φ.average_difference h ht


variable [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.PseudoMetrizableSpace K]

def Invariant (μ : Measure K) : Prop :=
  ∀ s : ℝ, 0 ≤ s → μ.map (fun x => φ.run (s,x)) = μ

theorem invariant_iff (μ : Measure K) [IsProbabilityMeasure μ] :
    φ.Invariant μ ↔ Stationary φ.differences μ := by
  have hi : ∀ h : C(K, ℝ), Integrable h μ := fun h =>
    h.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : ∀ s : ℝ, ∀ h : C(K, ℝ),
      (∫ x, h x ∂μ.map (fun x => φ.run (s,x))) = ∫ x, φ.orbit h s x ∂μ := by
    intro s h
    exact integral_map (by fun_prop) (by fun_prop)
  constructor
  · intro hm d hd
    induction hd using Submodule.span_induction with
    | zero => simp
    | mem f hf =>
      obtain ⟨g,s,hs,rfl⟩ := hf
      simp only [ContinuousMap.sub_apply, integral_sub (hi g) (hi (φ.orbit g s)),
        ← he, hm s hs, sub_self]
    | add f g _ _ hf hg =>
      simp only [ContinuousMap.add_apply, integral_add (hi f) (hi g), hf, hg, add_zero]
    | smul a f _ hf => simp [integral_const_mul,hf]
  · intro hm s hs
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let h := f.toContinuousMap
    have hz := hm (h - φ.orbit h s) (Submodule.subset_span ⟨h,s,hs,rfl⟩)
    simp only [ContinuousMap.sub_apply, integral_sub (hi h) (hi (φ.orbit h s)), sub_eq_zero] at hz
    exact (he s h).trans hz.symm

omit [MeasurableSpace K] [BorelSpace K] [TopologicalSpace.PseudoMetrizableSpace K] in
private theorem of_bounds {h : C(K, ℝ)} (a : Lower φ.differences h)
    (b : Lower φ.differences (-h)) : φ.UniformZero h := by
  intro ε he
  filter_upwards [φ.lower_average a he,φ.lower_average b he] with T ha hb x
  have hi := hb x
  simp only [ContinuousMap.neg_apply,intervalIntegral.integral_neg,neg_div,neg_le_neg_iff] at hi
  exact abs_le.mpr ⟨ha x,hi⟩

theorem closure_iff (h : C(K, ℝ)) :
    h ∈ closure (φ.differences : Set C(K, ℝ)) ↔
    ∀ μ : Measure K, IsProbabilityMeasure μ → φ.Invariant μ →
      ∫ x, h x ∂μ = 0 := by
  refine Iff.trans (b := ∀ μ : Measure K, IsProbabilityMeasure μ → Stationary φ.differences μ →
      ∫ x, h x ∂μ = 0) ?_ ⟨fun a μ hp hi => a μ hp ((φ.invariant_iff μ).mp hi),
        fun a μ hp hs => a μ hp ((φ.invariant_iff μ).mpr hs)⟩
  refine Iff.trans ?_ (setpoint_iff φ.differences h)
  constructor
  · intro hc
    constructor
    · intro ε he
      obtain ⟨d,hd,hdist⟩ := Metric.mem_closure_iff.mp hc ε he
      refine ⟨d,hd,fun x => ?_⟩
      have hl := (ContinuousMap.dist_apply_le_dist (f := h) (g := d) x).trans_lt hdist
      rw [Real.dist_eq] at hl
      linarith [(abs_lt.mp hl).1]
    · intro ε he
      obtain ⟨d,hd,hdist⟩ := Metric.mem_closure_iff.mp hc ε he
      refine ⟨-d,φ.differences.neg_mem hd,fun x => ?_⟩
      have hl := (ContinuousMap.dist_apply_le_dist (f := h) (g := d) x).trans_lt hdist
      rw [Real.dist_eq] at hl
      simp only [ContinuousMap.neg_apply]
      linarith [(abs_lt.mp hl).2]
  · rintro ⟨a,b⟩
    exact φ.approximate (φ.of_bounds a b)

theorem uniform_iff (h : C(K, ℝ)) :
    φ.UniformZero h ↔ ∀ μ : Measure K, IsProbabilityMeasure μ → φ.Invariant μ →
      ∫ x, h x ∂μ = 0 := by
  refine ⟨fun hu => (φ.closure_iff h).mp (φ.approximate hu),fun hm ε he => ?_⟩
  obtain ⟨a,b⟩ := (setpoint_iff φ.differences h).mpr
    (fun μ hp hs => hm μ hp ((φ.invariant_iff μ).mpr hs))
  exact φ.of_bounds a b ε he

/-- On a nonempty compact state space the invariant-mean condition
always quantifies over at least one probability. -/
theorem exists_invariant [Nonempty K] :
    ∃ μ : Measure K, IsProbabilityMeasure μ ∧ φ.Invariant μ := by
  by_contra hn
  have hu : φ.UniformZero 1 := (φ.uniform_iff 1).mpr fun μ hp hi =>
    False.elim (hn ⟨μ,hp,hi⟩)
  obtain ⟨T,ht,hi⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hu (1/2) (by norm_num))).exists
  have he := hi (Classical.arbitrary K)
  simp [intervalIntegral.integral_const,ht.ne'] at he
  norm_num at he

end Forward
end CRNT.Dynamical
