import CRNT.Design.WeaklyReversibleTransfer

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

end CRNT.Examples.OpenRobustness
