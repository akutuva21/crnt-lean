import CRNT.Design.FlowCompleteness
import CRNT.Design.LongRunOutput

/-! # Direct transfer from a compact deterministic semiflow

Use finite-time Kurtz bounds, compactness in the initial condition and
invariance of the transition law. This route bypasses polynomial density
in the domain of the infinitesimal generator.
-/

noncomputable section
namespace CRNT.Dynamical
open Network Network.StationaryPermanence Filter Set MeasureTheory
open scoped Topology
variable {S : Type} [Fintype S] [DecidableEq S]
  {N : Network S} {k : N.RateConstants} {K : Set (Concentration S)}

structure Solves (N : Network S) (k : N.RateConstants) {K : Set (Concentration S)}
    (φ : Forward K) : Prop where
  nonneg : ∀ x ∈ K, ∀ i, 0 ≤ x i
  ode : ∀ x : K, ∀ t : ℝ, 0 < t → HasDerivAt (fun s => (φ.run (s,x)).val)
    (N.massActionVectorField k (φ.run (t,x))) t

variable [CompactSpace K] {φ : Forward K}

/-- Actual invariant probabilities satisfy every polynomial Liouville constraint. -/
theorem Solves.balanced {φ : Forward K} (sol : Solves N k φ) (μ : Measure K)
    [IsProbabilityMeasure μ] (hi : φ.Invariant μ) : Balanced N k K μ := by
  intro p
  apply (φ.uniform_iff (tests N k K p)).mp _ μ inferInstance hi
  have cert : Bound N k K (drift N k p) 0 ∧ Bound N k K (-(drift N k p)) 0 := by
    refine ⟨⟨p,fun x _ => by simp⟩,⟨-p,fun x _ => ?_⟩⟩
    simp [drift,slope,Finset.sum_neg_distrib]
  obtain ⟨B,hb⟩ := time_bound cert (continuous_drift N k p)
  intro ε he
  have ht : Tendsto (fun T : ℝ => B / T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds he)] with T hT hsmall x
  have seg : Segment N k K (fun t => (φ.run (t,x)).val) T :=
    ⟨fun t _ => (φ.run (t,x)).property,
      (continuous_subtype_val.comp (φ.run.continuous.comp
        (continuous_id.prodMk (continuous_const (y := x))))).continuousOn,
      fun t h => sol.ode x t h.1⟩
  exact (hb hT seg).trans (by rw [zero_add]; exact le_of_lt hsmall)

private def err (x y : Concentration S) := ∑ i, (x i - y i)^2

omit [DecidableEq S] in
private theorem err_nn (x y : Concentration S) : 0 ≤ err x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq S] in
private theorem continuity_bound (g : C(K, ℝ)) {ε : ℝ} (he : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ x y : K, |g x - g y| ≤ ε + A * err x.val y.val := by
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous g.continuous) ε he
  refine ⟨(2*‖g‖+1)/δ^2,by positivity,fun x y => ?_⟩
  by_cases h : dist x y < δ
  · rw [← Real.dist_eq]
    exact (hu h).le.trans (le_add_of_nonneg_right
      (mul_nonneg (by positivity) (err_nn _ _)))
  have hi : δ^2 ≤ err x.val y.val := by
    by_contra! hl
    apply h
    change dist x.val y.val < δ
    rw [dist_eq_norm,pi_norm_lt_iff hδ]
    intro i
    rw [Pi.sub_apply,Real.norm_eq_abs]
    have hle : (x.val i - y.val i)^2 ≤ err x.val y.val :=
      Finset.single_le_sum (f := fun j => (x.val j - y.val j)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    nlinarith [sq_abs (x.val i - y.val i)]
  have hj : 2 * ‖g‖ + 1 ≤ (2*‖g‖+1)/δ^2 * err x.val y.val := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [← Real.norm_eq_abs]
  linarith [norm_sub_le (g x) (g y),g.norm_coe_le_norm x,g.norm_coe_le_norm y]

/-- Uniformity in the initial density for a fixed time. The nearby trajectory
used in the Gronwall estimate is frozen before applying compactness. -/
private theorem tracking (sol : Solves N k φ) (hc : N.IsConservative)
    (g : C(K, ℝ)) {t ε : ℝ} (ht : 0 ≤ t) (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∀ (hv : 0 < V) (n : S → ℕ) (y : K), density V n = y.val →
      ∀ (F : Finset (S → ℕ)) (z : (S → ℕ) → K), (∀ m ∈ F, density V m = (z m).val) →
        let P := N.transition (N.volumeScale k V hv) t n
        (∑ m ∈ F, P m) = 1 → |(∑ m ∈ F, P m * g (z m)) - φ.orbit g t y| ≤ ε := by
  obtain ⟨w,hw,hpos⟩ := hc
  obtain ⟨A,hA,ha⟩ := continuity_bound g (show 0 < ε/3 by linarith)
  have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨R,hR⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hmw : Continuous (fun x : Concentration S => ∑ i, w i * x i) := by fun_prop
  obtain ⟨M,hM⟩ := hk.exists_bound_of_continuousOn hmw.continuousOn
  let P := fun (u : ℝ) (y : K) => ∀ (V : ℝ), V⁻¹ = u → ∀ (hv : 0 < V), 1 ≤ V →
    ∀ n, density V n = y.val →
      ∀ (F : Finset (S → ℕ)) (z : (S → ℕ) → K), (∀ m ∈ F, density V m = (z m).val) →
        let row := N.transition (N.volumeScale k V hv) t n
        (∑ m ∈ F, row m) = 1 → |(∑ m ∈ F, row m * g (z m)) - φ.orbit g t y| ≤ ε
  suffices hu : ∀ᶠ u in 𝓝 (0:ℝ), ∀ y ∈ (univ : Set K), P u y by
    filter_upwards [tendsto_inv_atTop_zero.eventually hu,eventually_ge_atTop 1] with V h h1 hv n y
    exact h y (mem_univ _) V rfl hv h1 n
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro x _
  let X := fun s => (φ.run (s,x)).val
  have hX : Continuous X := by unfold X; fun_prop
  have hb : ∀ s ∈ Icc 0 t, X s ∈ Icc (0 : Concentration S) fun _ => R := by
    intro s _
    refine ⟨sol.nonneg _ (φ.run (s,x)).property,fun i => ?_⟩
    exact (le_abs_self _).trans ((norm_le_pi_norm (X s) i).trans (hR _ (φ.run (s,x)).property))
  obtain ⟨c,d,_,_,hll⟩ := N.conservative_lln k hw hpos (abs_nonneg M) X hX.continuousOn
    (fun s hs => sol.ode x s hs.1) hb
  let G := fun q : ℝ × K => gronwallBound (err q.2.val x.val) c (d*q.1) t
  have hg : Continuous G := by
    have herr : Continuous (fun q : ℝ × K => err q.2.val x.val) :=
      continuous_finsetSum _ fun i _ => ((((continuous_apply i).comp continuous_subtype_val).comp
        continuous_snd).sub continuous_const).pow 2
    unfold G gronwallBound
    split_ifs <;> fun_prop
  have hg0 : G (0,x) = 0 := by simp [G,gronwallBound,err]
  have hu : ∀ᶠ q : ℝ × K in 𝓝 (0,x), A * G q < ε/3 := by
    exact ((hg.const_mul A).tendsto (0,x)).eventually (gt_mem_nhds (show A * G (0,x) < ε/3 by
      rw [hg0,mul_zero]; positivity))
  have hu' : ∀ᶠ q : ℝ × K in 𝓝 (0,x), |φ.orbit g t x - φ.orbit g t q.2| < ε/3 := by
    have hh : Continuous (fun q : ℝ × K => |φ.orbit g t x - φ.orbit g t q.2|) := by fun_prop
    exact (hh.tendsto (0,x)).eventually (gt_mem_nhds (show |φ.orbit g t x - φ.orbit g t x| < ε/3 by
      rw [sub_self,abs_zero]; positivity))
  filter_upwards [hu,hu'] with q hsmall hnear V hV hv h1 n hn F z hz _ hsum
  let row := N.transition (N.volumeScale k V hv) t n
  have hr : ∀ m, 0 ≤ row m := N.transition_nonneg _ ht n
  have hm : ∑ i, w i * (n i : ℝ) ≤ |M| * V := by
    rw [← div_le_iff₀ hv,Finset.sum_div]
    simp_rw [mul_div_assoc]
    change ∑ i, w i * density V n i ≤ _
    rw [hn]
    exact (le_abs_self _).trans ((hM _ q.2.property).trans (le_abs_self M))
  have hbound : (∑ m ∈ F, row m * err (z m).val (X t)) ≤ G q := by
    have hi := hll V h1 n hm t ⟨ht,le_rfl⟩
    have hs : Summable (fun m => row m * err (density V m) (X t)) := by
      have hcons : N.IsConservative := ⟨w,hw,hpos⟩
      refine summable_of_ne_finset_zero (s := N.reachClass (N.volumeScale k V hv) hcons n)
        fun m hnot => ?_
      have h0 : row m = 0 := N.transition_eq_zero_of_not_reachPos _ t
        (mt (N.mem_reachClass _ hcons).mpr hnot)
      rw [h0,zero_mul]
    refine le_trans (le_of_eq (Finset.sum_congr rfl (fun m hm' => ?_)))
      ((hs.sum_le_tsum F (fun m _ => mul_nonneg (hr m) (err_nn _ _))).trans ?_)
    · rw [hz m hm']
    · have hx : X 0 = x.val := by simp [X,φ.start]
      unfold G
      rw [← hV, ← div_eq_mul_inv]
      rw [← hn]
      rw [← hx]
      exact hi
  change ∑ m ∈ F, row m = 1 at hsum
  change |(∑ m ∈ F, row m * g (z m)) - _| ≤ _
  have hi : |(∑ m ∈ F, row m * g (z m)) - φ.orbit g t x| ≤ ε/3 + A * G q := by
    have hl : ∀ m, |row m * (g (z m) - φ.orbit g t x)| ≤
        row m * (ε/3) + A * (row m * err (z m).val (X t)) := by
      intro m
      rw [abs_mul,abs_of_nonneg (hr m)]
      exact (mul_le_mul_of_nonneg_left (ha (z m) (φ.run (t,x))) (hr m)).trans_eq (by
        change row m * (ε/3 + A * err (z m).val (X t)) = _
        ring)
    have hj := (Finset.abs_sum_le_sum_abs _ F).trans (Finset.sum_le_sum (fun m _ => hl m))
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
      ← Finset.mul_sum,hsum,one_mul] at hj
    exact hj.trans (by gcongr)
  exact (abs_sub_le _ (φ.orbit g t x) _).trans (by linarith)


/-- Finite samples of K with a stationary transition kernel at each time. -/
private structure Sample (N : Network S) (k : N.RateConstants) (K : Set (Concentration S))
    {V : ℝ} (hv : 0 < V) where
  F : Finset (S → ℕ)
  z : (S → ℕ) → K
  hz : ∀ m ∈ F, density V m = (z m).val
  π : (S → ℕ) → ℝ
  pos : ∀ n, 0 ≤ π n
  total : ∑ n ∈ F, π n = 1
  rows : ∀ t : ℝ, 0 ≤ t → ∀ n ∈ F, ∑ m ∈ F, N.transition (N.volumeScale k V hv) t n m = 1
  inv : ∀ t : ℝ, 0 ≤ t → ∀ m,
    ∑ n ∈ F, π n * N.transition (N.volumeScale k V hv) t n m = π m

private def Sample.E {V : ℝ} {hv : 0 < V} (s : Sample N k K hv) (g : C(K, ℝ)) :=
  ∑ n ∈ s.F, s.π n * g (s.z n)

omit [CompactSpace K] in
private theorem Sample.bound {V : ℝ} {hv : 0 < V} (s : Sample N k K hv)
    {f : (S → ℕ) → ℝ} {ε : ℝ} (h : ∀ n ∈ s.F, |f n| ≤ ε) :
    |∑ n ∈ s.F, s.π n * f n| ≤ ε := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ n ∈ s.F, s.π n * ε := Finset.sum_le_sum fun n hn => by
      rw [abs_mul, abs_of_nonneg (s.pos n)]
      exact mul_le_mul_of_nonneg_left (h n hn) (s.pos n)
    _ = ε := by rw [← Finset.sum_mul,s.total,one_mul]

private def Small (N : Network S) (k : N.RateConstants) (g : C(K, ℝ)) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ V : ℝ in atTop, ∀ (hv : 0 < V) (s : Sample N k K hv), |s.E g| ≤ ε

private theorem differences_small (sol : Solves N k φ) (hc : N.IsConservative)
    (d : C(K, ℝ)) (hd : d ∈ φ.differences) : Small N k d := by
  induction hd using Submodule.span_induction with
  | zero => exact fun ε he => Eventually.of_forall fun _ _ _ => by simp [Sample.E,he.le]
  | add f g _ _ hf hg =>
    intro ε he
    filter_upwards [hf _ (half_pos he),hg _ (half_pos he)] with V ha hb hv s
    have h : s.E (f+g) = s.E f + s.E g := by simp [Sample.E,mul_add,Finset.sum_add_distrib]
    rw [h]
    exact (abs_add_le _ _).trans (by linarith [ha hv s,hb hv s])
  | smul a f _ hf =>
    intro ε he
    filter_upwards [hf (ε/(|a|+1)) (by positivity)] with V ha hv s
    have h : s.E (a • f) = a * s.E f := by
      simp [Sample.E,Finset.mul_sum,mul_left_comm]
    rw [h,abs_mul]
    nlinarith [(le_div_iff₀ (show 0 < |a|+1 by positivity)).mp (ha hv s),abs_nonneg (s.E f)]
  | mem f hf =>
    obtain ⟨g,t,ht,rfl⟩ := hf
    intro ε he
    filter_upwards [tracking sol hc g ht he] with V hh hv s
    let P := N.transition (N.volumeScale k V hv) t
    let f := fun n => (∑ m ∈ s.F, P n m * g (s.z m)) - φ.orbit g t (s.z n)
    have hb := s.bound (f := f) (ε := ε) (fun n hn =>
      hh hv n _ (s.hz n hn) s.F s.z s.hz (s.rows t ht n hn))
    have h : s.E (g - φ.orbit g t) = ∑ n ∈ s.F, s.π n * f n := by
      simp only [Sample.E,ContinuousMap.sub_apply,f,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
      congr 1
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [← mul_assoc,← Finset.sum_mul,P,s.inv t ht]
    rwa [h]

/-- If all invariant flow probabilities agree on the centered output, every
stationary count law on any class contained in K approaches the same value.
The convergence is uniform across all such classes. -/
theorem conservative_flow_transfer (sol : Solves N k φ) (hc : N.IsConservative)
    (h : Concentration S → ℝ) (hh : Continuous h)
    (hm : ∀ μ : Measure K, IsProbabilityMeasure μ → φ.Invariant μ → ∫ x : K, h x ∂μ = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∀ (hv : 0 < V) (o : S → ℕ) π,
      InvariantOn N (N.volumeScale k V hv) o π →
      (∀ n, (N.jumpSystem (N.volumeScale k V hv)).ReachPos o n → density V n ∈ K) →
      |mean V π h| < ε := by
  classical
  let g : C(K, ℝ) := ⟨fun x => h x,hh.comp continuous_subtype_val⟩
  obtain ⟨d,hd,hclose⟩ := Metric.mem_closure_iff.mp ((φ.closure_iff g).mpr hm)
    (ε/3) (by positivity)
  filter_upwards [differences_small sol hc d hd (ε/3) (by positivity)]
    with V hV hv o π hp hk
  let kv := N.volumeScale k V hv
  let F := N.reachClass kv hc o
  have hz : ∀ n ∉ F, π n = 0 := fun n hn => hp.2.2.1 n (mt (N.mem_reachClass kv hc).mpr hn)
  have hs : ∀ n ∈ F, density V n ∈ K := fun n hn => hk n ((N.mem_reachClass kv hc).mp hn)
  let z := fun n => if hn : n ∈ F then (⟨density V n,hs n hn⟩ : K)
    else ⟨density V o,hk o Relation.ReflTransGen.refl⟩
  have hZ : ∀ n ∈ F, density V n = (z n).val := fun n hn => by simp [z,hn]
  have hrow : ∀ t : ℝ, 0 ≤ t → ∀ n ∈ F, ∑ m ∈ F, N.transition kv t n m = 1 := by
    intro t ht n hn
    rw [← (N.hasSum_transition_one_of_conservative kv hc n ht).tsum_eq]
    symm
    refine tsum_eq_sum fun m hm' => N.transition_eq_zero_of_not_reachPos _ t fun hnm => ?_
    exact hm' ((N.mem_reachClass kv hc).mpr (((N.mem_reachClass kv hc).mp hn).trans hnm))
  have hi : ∀ t : ℝ, 0 ≤ t → ∀ m, ∑ n ∈ F, π n * N.transition kv t n m = π m := by
    intro t ht m
    exact (tsum_eq_sum (s := F) (f := fun n => π n * N.transition kv t n m)
      (fun n hn => by simp [hz n hn])).symm.trans (hp.2.2.2 t ht m)
  let s : Sample N k K hv :=
    ⟨F,z,hZ,π,hp.1,(tsum_eq_sum hz).symm.trans hp.2.1.tsum_eq,hrow,hi⟩
  have hmean : mean V π h = s.E g := by
    unfold mean
    rw [tsum_eq_sum (s := F) (fun n hn => by simp [hz n hn])]
    exact Finset.sum_congr rfl fun n hn => congrArg (fun y => π n * h y) (hZ n hn)
  have hj : |s.E g - s.E d| ≤ ε/3 := by
    have hdiff : s.E g - s.E d = ∑ n ∈ s.F, s.π n * (g (s.z n) - d (s.z n)) := by
      simp [Sample.E,mul_sub,Finset.sum_sub_distrib]
    rw [hdiff]
    apply s.bound
    intro n _
    rw [← Real.dist_eq]
    exact (ContinuousMap.dist_apply_le_dist (s.z n)).trans hclose.le
  rw [hmean]
  have ha := abs_sub_le (s.E g) (s.E d) 0
  simp only [sub_zero] at ha
  linarith [hV hv s]

end CRNT.Dynamical
