import CRNT.Design.LieTransport

/-! # Polynomial Liouville balance is flow invariance

On any compact region carrying a continuous mass-action semiflow, the
uniform closure of polynomial drifts coincides with the uniform closure
of finite time differences. In particular one polynomial per accuracy
suffices for a two-sided certificate.
-/

noncomputable section
namespace CRNT.Dynamical
open MeasureTheory Set
variable {S : Type} [Fintype S] [DecidableEq S]
  {N : Network S} {k : N.RateConstants} {K : Set (Concentration S)}
  [CompactSpace K] {φ : Forward K}

theorem Solves.differences_le (sol : Solves N k φ) :
    φ.differences ≤ (tests N k K).range.topologicalClosure := by
  let D := (tests N k K).range.topologicalClosure
  have hclosed : IsClosed (D : Set C(K,ℝ)) := Submodule.isClosed_topologicalClosure _
  have hQ : ∀ p, D.mkQL (poly K (lie N k p)) = 0 := by
    intro p
    apply (Submodule.Quotient.mk_eq_zero D).mpr
    apply Submodule.le_topologicalClosure
    exact ⟨p,ContinuousMap.ext fun x => (eval_lie N k p x.val).symm⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨g,t,ht,rfl⟩
  apply (Submodule.Quotient.mk_eq_zero D).mp
  change D.mkQL (g - φ.orbit g t) = 0
  rw [map_sub,sub_eq_zero]
  exact (Solves.transport_eq (E := C(K,ℝ) ⧸ D) (K := K) D.mkQL sol hQ g ht).symm

omit [DecidableEq S] in
private theorem stationary_limit {D : Submodule ℝ C(K,ℝ)} {μ : Measure K}
    [IsProbabilityMeasure μ] (hs : Stationary D μ) : Stationary D.topologicalClosure μ := by
  intro f hf
  apply (setpoint_iff D f).mp _ μ inferInstance hs
  have approx : ∀ ε : ℝ, 0 < ε → ∃ d ∈ D, ∀ x, |f x - d x| ≤ ε := by
    intro ε he
    obtain ⟨d,hd,hi⟩ := Metric.mem_closure_iff.mp
      (show f ∈ closure (D : Set C(K,ℝ)) from hf) ε he
    exact ⟨d,hd,fun x => (ContinuousMap.dist_apply_le_dist x).trans hi.le⟩
  constructor
  · intro ε he
    obtain ⟨d,hd,hi⟩ := approx ε he
    exact ⟨d,hd,fun x => by linarith [(abs_le.mp (hi x)).1]⟩
  · intro ε he
    obtain ⟨d,hd,hi⟩ := approx ε he
    exact ⟨-d,D.neg_mem hd,fun x => by
      simp only [ContinuousMap.neg_apply]; linarith [(abs_le.mp (hi x)).2]⟩

/-- Infinitesimal stationarity on polynomials suffices for invariance of
the probability itself under every forward time map. -/
theorem Solves.invariant_iff_balanced (sol : Solves N k φ) (μ : Measure K)
    [IsProbabilityMeasure μ] : φ.Invariant μ ↔ Balanced N k K μ := by
  refine ⟨sol.balanced μ,fun hb => (φ.invariant_iff μ).mpr ?_⟩
  have hs : Stationary (tests N k K).range μ := by
    rintro _ ⟨p,rfl⟩
    exact hb p
  exact fun d hd => stationary_limit hs d (sol.differences_le hd)

theorem Solves.closures (sol : Solves N k φ) :
    (tests N k K).range.topologicalClosure = φ.differences.topologicalClosure := by
  refine le_antisymm (Submodule.topologicalClosure_minimal _ ?_ (Submodule.isClosed_topologicalClosure _))
    (Submodule.topologicalClosure_minimal _ sol.differences_le (Submodule.isClosed_topologicalClosure _))
  rintro _ ⟨p,rfl⟩
  exact (φ.closure_iff _).mpr fun μ hp hi => sol.balanced μ hi p

theorem Solves.polynomial_iff (sol : Solves N k φ) (g : C(K,ℝ)) :
    φ.UniformZero g ↔ ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial S ℝ,
      ∀ x : K, |g x - drift N k p x| < ε := by
  rw [φ.uniform_iff, ← φ.closure_iff]
  change g ∈ φ.differences.topologicalClosure ↔ _
  rw [← sol.closures]
  change g ∈ closure ((tests N k K).range : Set C(K,ℝ)) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro ha ε he
    obtain ⟨_,⟨p,rfl⟩,hi⟩ := ha ε he
    exact ⟨p,fun x => (ContinuousMap.dist_apply_le_dist x).trans_lt hi⟩
  · intro ha ε he
    obtain ⟨p,hp⟩ := ha _ (half_pos he)
    refine ⟨_,⟨p,rfl⟩,?_⟩
    rw [dist_eq_norm]
    exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr
      fun x => (hp x).le) (half_lt_self he)

end CRNT.Dynamical
