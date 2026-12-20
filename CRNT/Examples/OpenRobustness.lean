import CRNT.Design.StationaryMoments

/-! # Concentration without complex balance or a conservation law

The network 0 ⇌ X ⇌ 2X has rates (3,1,1,3). Its deterministic field
is 3(1 − x²), while the two reversible pairs balance at different points.
-/

noncomputable section
namespace CRNT.Examples.OpenRobustness
open Dynamical Network Network.StationaryPermanence Filter MvPolynomial
open scoped Topology

abbrev net : Network Unit :=
  ⟨Fin 4,inferInstance,inferInstance,
    ![⟨fun _ => 0,fun _ => 1⟩,⟨fun _ => 1,fun _ => 0⟩,
      ⟨fun _ => 1,fun _ => 2⟩,⟨fun _ => 2,fun _ => 1⟩]⟩

def k : net.RateConstants := ⟨![3,1,1,3],by intro r; fin_cases r <;> norm_num⟩

theorem wr : net.WeaklyReversible := by
  intro r
  fin_cases r
  · exact net.reaches_of_reaction 1
  · exact net.reaches_of_reaction 0
  · exact net.reaches_of_reaction 3
  · exact net.reaches_of_reaction 2

theorem no_complex_balance (x : Concentration Unit) : ¬ net.IsComplexBalanced k x := by
  intro hc
  have h0 := hc _ (net.source_mem_complexes 0)
  have h2 := hc _ (net.source_mem_complexes 3)
  simp [inflow,outflow,Fin.sum_univ_four,massActionRate,k,Complex.massActionMonomial,
    funext_iff] at h0 h2
  nlinarith

theorem dissipates (x : Concentration Unit) (hx : 0 ≤ x ()) :
    drift net k ((X () - 1)^2) x ≤ -(x () - 1)^2 := by
  simp [drift,Dynamical.slope,pow_two,massActionVectorField_apply,Fin.sum_univ_four,
    massActionRate,k,Complex.massActionMonomial,reactionVector,Reaction.vector]
  nlinarith [mul_nonneg hx (sq_nonneg (x () - 1)),sq_nonneg (x () - 1)]

/-- No stationary distribution formula is assumed. All positive anchors
lead to concentration near one for every fixed tolerance. -/
theorem concentration {o : ℝ → Unit → ℕ} {x : Concentration Unit} (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn net (net.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π → ∀ δ : ℝ, 0 < δ →
        (∑' n, if δ ≤ |(n () : ℝ) / V - 1| then π n else 0) ≤
          (D / V) / min 1 (δ^2) := by
  obtain ⟨a,b,l⟩ := localize_wr wr k hx ho
  exact l.concentration (fun z => z () - 1) ((X () - 1)^2)
    (fun z hz => dissipates z (l.positive.le.trans (hz.1 ())))

/-- A stronger conclusion than the probability bound. The squared error
is integrable without truncation and its stationary mean is O(1/V). -/
theorem mean_square {o : ℝ → Unit → ℕ} {x : Concentration Unit} (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn net (net.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π →
        Summable (fun n => π n * ((n () : ℝ) / V - 1)^2) ∧
        (∑' n, π n * ((n () : ℝ) / V - 1)^2) ≤ D/V := by
  let f := fun z : Concentration Unit => (z () - 1)^2
  have hg : ExponentialGrowth f := by
    convert polynomial_growth ((X () - 1)^2) using 1
    funext z
    simp [f]
  have certs : ∀ a b : ℝ, 0 < a → a ≤ b →
      Bound net k (band Unit a b) f 0 ∧ Bound net k (band Unit a b) (-f) 0 := by
    intro a b ha _
    constructor
    · exact ⟨0,fun z _ => by simp [drift,Dynamical.slope,f,sq_nonneg]⟩
    · refine ⟨(X () - 1)^2,fun z hz => ?_⟩
      rw [add_zero]
      exact dissipates z (ha.le.trans (hz.1 ()))
  obtain ⟨D,hd⟩ := rate_growth wr (by unfold f; fun_prop) hg hx ho le_rfl certs
  refine ⟨D,?_⟩
  filter_upwards [hd] with V hV
  obtain ⟨hv,ex,hi⟩ := hV
  refine ⟨hv,ex,fun π hp => ⟨(hi π hp).1,?_⟩⟩
  have hb := (hi π hp).2
  rw [zero_add] at hb
  exact (le_abs_self _).trans hb

end CRNT.Examples.OpenRobustness
