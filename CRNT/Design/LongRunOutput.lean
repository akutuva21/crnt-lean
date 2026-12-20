import CRNT.Design.RobustnessTransfer

/-! # Uniform time averages along mass-action trajectories
The same polynomial tests used for stationary means control the endpoints
of any finite orbit segment in K. No attraction or mixing assumption is needed.
-/

noncomputable section
namespace CRNT.Dynamical
open Set MeasureTheory MvPolynomial Filter
open scoped Topology
variable {S : Type} [Fintype S] [DecidableEq S]

structure Segment (N : Network S) (k : N.RateConstants) (K : Set (Concentration S))
    (x : ℝ → Concentration S) (T : ℝ) : Prop where
  stays : ∀ t ∈ Icc 0 T, x t ∈ K
  continuous : ContinuousOn x (Icc 0 T)
  ode : ∀ t ∈ Ioo 0 T, HasDerivAt x (N.massActionVectorField k (x t)) t

def average (x : ℝ → Concentration S) (T : ℝ) (h : Concentration S → ℝ) : ℝ :=
  (∫ t in (0:ℝ)..T, h (x t)) / T

variable {N : Network S} {k : N.RateConstants} {K : Set (Concentration S)}
  {h : Concentration S → ℝ} {ε : ℝ}

theorem Bound.time [CompactSpace K] (b : Bound N k K h ε) (hc : Continuous h) :
    ∃ B : ℝ, ∀ {T : ℝ}, 0 < T → ∀ {x}, Segment N k K x T →
      -(ε + B / T) ≤ average x T h := by
  obtain ⟨p,hp⟩ := b
  have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn (MvPolynomial.continuous_eval p).continuousOn
  refine ⟨2*M, fun {T} ht {x} seg => ?_⟩
  have h0 := hM _ (seg.stays 0 ⟨le_rfl,ht.le⟩)
  have hT := hM _ (seg.stays T ⟨ht.le,le_rfl⟩)
  rw [Real.norm_eq_abs] at h0 hT
  have hx : ContinuousOn x (Icc 0 T) := seg.continuous
  have hi : ∀ f : Concentration S → ℝ, Continuous f →
      IntervalIntegrable (fun t => f (x t)) volume 0 T := by
    intro f hf
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact hf.comp_continuousOn hx
  have hd := hi _ (continuous_drift N k p)
  have he : (∫ t in (0:ℝ)..T, drift N k p (x t)) = eval (x T) p - eval (x 0) p := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      ((MvPolynomial.continuous_eval p).comp_continuousOn hx)
      (fun t hm => along p (seg.ode t hm)) hd
  have hl := intervalIntegral.integral_mono_on ht.le hd ((hi _ hc).add
    (intervalIntegrable_const (c := ε))) (fun t hm => hp _ (seg.stays t hm))
  rw [he] at hl
  simp only [intervalIntegral.integral_add (hi _ hc) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hl
  unfold average
  field_simp
  linarith [(abs_le.mp h0).2, (abs_le.mp hT).1]

theorem time_bound [CompactSpace K] (b : Bound N k K h ε ∧ Bound N k K (-h) ε)
    (hc : Continuous h) :
    ∃ B : ℝ, ∀ {T : ℝ}, 0 < T → ∀ {x}, Segment N k K x T →
      |average x T h| ≤ ε + B / T := by
  obtain ⟨A,hA⟩ := b.1.time hc
  obtain ⟨B,hB⟩ := b.2.time hc.neg
  refine ⟨max A B, fun {T} ht {x} seg => abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_trans (neg_le_neg (by gcongr; exact le_max_left _ _)) (hA ht seg)
  · have hi := hB ht seg
    have he : average x T (-h) = -average x T h := by
      simp [average, intervalIntegral.integral_neg, neg_div]
    rw [he, neg_le_neg_iff] at hi
    exact hi.trans (by gcongr; exact le_max_right _ _)

theorem Regulated.time_average [CompactSpace K] (hr : Regulated N k K h) (hc : Continuous h)
    (hε : 0 < ε) : ∀ᶠ T : ℝ in atTop, ∀ {x}, Segment N k K x T → |average x T h| < ε := by
  obtain ⟨B,hB⟩ := time_bound ((complete N k K hc).mp hr _ (half_pos hε)) hc
  have ht : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds (half_pos hε))]
    with T hT he x seg
  exact (hB hT seg).trans_lt (by change B / T < ε/2 at he; linarith)

end CRNT.Dynamical
