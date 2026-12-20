import CRNT.Design.Liouville
import CRNT.Design.WeaklyReversibleTransfer

/-! # From pointwise time averages to stationary means for weakly reversible networks

The initial box supplied by stationary permanence need not be invariant.
Enclose it in one positive trapping polytope, upgrade pointwise time
averages there by dominated convergence, and restrict the resulting
polynomial tests back to the initial box.
-/

noncomputable section
namespace CRNT.Dynamical
open MeasureTheory Set Filter Network Network.StationaryPermanence
open scoped Topology NNReal

theorem Forward.uniform_of_pointwise {K : Type} [TopologicalSpace K] [CompactSpace K]
    [T2Space K] [TopologicalSpace.PseudoMetrizableSpace K] (φ : Forward K) (g : C(K,ℝ))
    (h : ∀ x, Tendsto (fun T : ℝ => (∫ t in (0:ℝ)..T, g (φ.run (t,x))) / T)
      atTop (𝓝 0)) : φ.UniformZero g := by
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  apply (φ.uniform_iff g).mpr
  intro μ hp hi
  let A := fun T : ℝ => T⁻¹ • (∫ t in (0:ℝ)..T, φ.orbit g t)
  have ha : ∀ T : ℝ, ∀ x, A T x = (∫ t in (0:ℝ)..T, g (φ.run (t,x))) / T := by
    intro T x
    have hx := (ContinuousMap.evalCLM ℝ (M := ℝ) x).intervalIntegral_comp_comm
      ((φ.orbit g).continuous.intervalIntegrable (μ := volume) 0 T)
    change T⁻¹ * (ContinuousMap.evalCLM ℝ x) (∫ t in (0:ℝ)..T, φ.orbit g t) = _
    rw [← hx,div_eq_inv_mul]
    rfl
  have he : ∀ T : ℝ, 0 < T → (∫ x, g x ∂μ) = ∫ x, A T x ∂μ := by
    intro T ht
    have hz := (φ.closure_iff (g - A T)).mp (φ.average_difference g ht) μ hp hi
    have hint : ∀ f : C(K,ℝ), Integrable f μ := fun f =>
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    simpa only [ContinuousMap.sub_apply,integral_sub (hint g) (hint (A T)),sub_eq_zero] using hz
  have ht : Tendsto (fun T => ∫ x, A T x ∂μ) atTop (𝓝 0) := by
    rw [← integral_zero K ℝ (μ := μ)]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖g‖)
      (Eventually.of_forall fun T => (A T).continuous.aestronglyMeasurable) _
      (integrable_const _)
    · exact Eventually.of_forall fun x => by simp_rw [ha]; exact h x
    · filter_upwards [eventually_gt_atTop 0] with T hT
      refine Eventually.of_forall fun x => ?_
      rw [ha,norm_div,Real.norm_eq_abs T,abs_of_pos hT,div_le_iff₀ hT]
      simpa [abs_of_pos hT] using intervalIntegral.norm_integral_le_of_norm_le_const
        (a := 0) (b := T) (f := fun t => g (φ.run (t,x))) (C := ‖g‖)
        (fun _ _ => g.norm_coe_le_norm _)
  exact tendsto_nhds_unique tendsto_const_nhds
    (ht.congr' ((eventually_gt_atTop 0).mono fun T hT => (he T hT).symm))

variable {S : Type} [Fintype S] [DecidableEq S] {N : Network S} {k : N.RateConstants}

/-- A centered output has zero time average on each positive orbit,
with no rate or uniformity assumed. -/
def TimeRegulated (N : Network S) (k : N.RateConstants) (h : Concentration S → ℝ) : Prop :=
  ∀ γ : ℝ → Concentration S, (∀ t : ℝ, 0 ≤ t → (γ t).Positive) →
    (∀ t : ℝ, 0 < t → HasDerivAt γ (N.massActionVectorField k (γ t)) t) →
    ContinuousOn γ (Ici 0) → Tendsto (fun T => average γ T h) atTop (𝓝 0)

variable [Nonempty S] {h : Concentration S → ℝ}

/-- On every compact set of positive initial conditions a single polynomial
approximates the output by its Lie derivative. The set can fail to be invariant. -/
theorem TimeRegulated.approximate (hr : TimeRegulated N k h) (hw : N.WeaklyReversible)
    (hc : Continuous h) {U : Set (Concentration S)} (hu : IsCompact U)
    (hp : ∀ x ∈ U, x.Positive) {ε : ℝ} (he : 0 < ε) :
    ∃ p : MvPolynomial S ℝ, ∀ x ∈ U, |h x - drift N k p x| < ε := by
  rcases U.eq_empty_or_nonempty with rfl|hne
  · exact ⟨0,by simp⟩
  obtain ⟨P,η,M,F,G,hsub,hP,hη,_,hb,_,hF,hG⟩ :=
    N.weaklyReversible_compact_flow k hw U hu hne hp
  have : CompactSpace P := isCompact_iff_compactSpace.mp hP
  have hpos : ∀ x ∈ P, x.Positive := fun x hx i => hη.trans_le (hb x hx i).1
  have hmem : ∀ t : ℝ, ∀ x : P, F t.toNNReal x.val ∈ P := by
    intro t x
    rw [hF]
    exact (hG _ x.property _ t.toNNReal.coe_nonneg).1
  let φ : Forward P :=
    { run := ⟨fun z => ⟨F z.1.toNNReal z.2.val,hmem _ _⟩, by fun_prop⟩
      start := fun x => Subtype.ext (by simp)
      advance := fun s t hs ht x => Subtype.ext (by
        change F s.toNNReal (F t.toNNReal x.val) = F (t+s).toNNReal x.val
        rw [Real.toNNReal_add ht hs,add_comm,F.map_add]) }
  have sol : Solves N k φ := by
    refine ⟨fun x hx i => (hpos x hx i).le,fun x t ht => ?_⟩
    have heq : ∀ u : ℝ, 0 < u → (φ.run (u,x)).val = G x.val u := by
      intro u hu'
      change F u.toNNReal x.val = _
      rw [hF,Real.coe_toNNReal u hu'.le]
    change HasDerivAt _ (N.massActionVectorField k (φ.run (t,x)).val) t
    rw [heq t ht]
    exact (hG _ x.property t ht.le).2.congr_of_eventuallyEq
      ((lt_mem_nhds ht).mono fun u hu' => heq u hu')
  let g : C(P,ℝ) := ⟨fun x => h x.val,hc.comp continuous_subtype_val⟩
  have hg : φ.UniformZero g := by
    apply φ.uniform_of_pointwise
    intro x
    exact hr (fun t => (φ.run (t,x)).val) (fun t _ => hpos _ (φ.run (t,x)).property)
      (sol.ode x) (continuous_subtype_val.comp
        (φ.run.continuous.comp (continuous_id.prodMk continuous_const))).continuousOn
  obtain ⟨p,hp'⟩ := (sol.polynomial_iff g).mp hg ε he
  exact ⟨p,fun x hx => hp' ⟨x,hsub hx⟩⟩

omit [Nonempty S] in
private theorem regulated_of_approximation (hc : Continuous h)
    {U : Set (Concentration S)} [CompactSpace U]
    (ha : ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial S ℝ, ∀ x ∈ U, |h x - drift N k p x| < ε) :
    Regulated N k U h := by
  apply (complete N k U hc).mpr
  intro ε he
  obtain ⟨p,hp'⟩ := ha ε he
  refine ⟨⟨p,fun x hx => by linarith [(abs_lt.mp (hp' x hx)).1]⟩,⟨-p,fun x hx => ?_⟩⟩
  have hi : drift N k (-p) x = -drift N k p x := by simp [drift,slope,Finset.sum_neg_distrib]
  rw [hi,Pi.neg_apply]
  linarith [(abs_lt.mp (hp' x hx)).2]

theorem TimeRegulated.regulated (hr : TimeRegulated N k h) (hw : N.WeaklyReversible)
    (hc : Continuous h) {U : Set (Concentration S)} [CompactSpace U]
    (hp : ∀ x ∈ U, x.Positive) : Regulated N k U h := by
  exact regulated_of_approximation hc fun _ he =>
    hr.approximate hw hc (isCompact_iff_compactSpace.mpr inferInstance) hp he

theorem TimeRegulated.transfer (hr : TimeRegulated N k h) (hw : N.WeaklyReversible)
    (hc : Continuous h) (hb : ∃ H, ∀ z, |h z| ≤ H)
    {o : ℝ → S → ℕ} {x : Concentration S} (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π → |mean V π h| < ε := by
  obtain ⟨a,b,ha,_,hl⟩ := weakly_reversible_transfer hw k hx ho
  exact hl h hc hb (hr.regulated hw hc (fun z hz i => ha.trans_le (hz.1 i))) ε he

/-- Global dynamical completeness on the positive orthant. Certificates
may depend on the compact set and the desired accuracy. -/
theorem timeRegulated_iff (hw : N.WeaklyReversible) (hc : Continuous h) :
    TimeRegulated N k h ↔ ∀ U : Set (Concentration S), IsCompact U →
      (∀ x ∈ U, x.Positive) → ∀ ε : ℝ, 0 < ε → ∃ p : MvPolynomial S ℝ,
        ∀ x ∈ U, |h x - drift N k p x| < ε := by
  refine ⟨fun hr _ hu hp _ he => hr.approximate hw hc hu hp he,?_⟩
  intro cert γ hpos hd hcont
  -- Shift the solution away from the initial endpoint, where only
  -- one-sided continuity was assumed.
  have hsol : ∀ t : ℝ, 0 ≤ t → HasDerivAt (fun u => γ (u+1))
      (N.massActionVectorField k (γ (t+1))) t := by
    intro t ht
    have hh : HasDerivAt (fun u : ℝ => u+1) 1 t := by
      simpa using (hasDerivAt_id t).add_const 1
    simpa [Function.comp_def] using (hd (t+1) (by linarith)).scomp t hh
  obtain ⟨a,b,ha,_,hb⟩ := N.weaklyReversible_confined_uniform k hw (hpos 1 zero_le_one)
  have ht := hb _ (show γ (0+1) = γ 1 by simp) hsol
  let U := (γ '' Icc 0 1) ∪ band S a b
  have hu : IsCompact U := (isCompact_Icc.image_of_continuousOn
    (hcont.mono Icc_subset_Ici_self)).union isCompact_Icc
  have hp : ∀ z ∈ U, z.Positive := by
    rintro _ (⟨t,hm,rfl⟩ | hmem)
    · exact hpos _ hm.1
    · exact fun i => ha.trans_le (hmem.1 i)
  have hs : ∀ T, Segment N k U γ T := by
    intro T
    refine ⟨fun t hm => ?_,hcont.mono Icc_subset_Ici_self,fun t hm => hd t hm.1⟩
    rcases le_total t 1 with h1|h1
    · exact Or.inl ⟨t,⟨hm.1,h1⟩,rfl⟩
    · have hi := ht (t-1) (by linarith)
      simp only [sub_add_cancel] at hi
      exact Or.inr ⟨fun i => (hi i).1,fun i => (hi i).2⟩
  have : CompactSpace U := isCompact_iff_compactSpace.mp hu
  have hr : Regulated N k U h := regulated_of_approximation hc (cert U hu hp)
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε he
  filter_upwards [hr.time_average hc he] with T hT
  exact hT (hs T)

end CRNT.Dynamical
