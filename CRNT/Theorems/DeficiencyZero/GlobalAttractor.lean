import CRNT.Theorems.DeficiencyZero.Existence
import CRNT.Dynamics.GlobalAttractorTheorem

/-!
# End-to-End Global Attractor Theorem for Weakly Reversible Deficiency-Zero Networks

For every weakly reversible chemical reaction network of deficiency zero and every choice of
positive rate constants, each positive stoichiometric compatibility class contains a unique
positive equilibrium, and every genuine positive forward trajectory in that class converges to it.

## Literature
* F. Horn and R. Jackson, *General mass action kinetics*, Arch. Ration. Mech. Anal. 47 (1972),
  81–116.
* M. Feinberg, *Complex balancing in general kinetic systems*, Arch. Ration. Mech. Anal. 49 (1972),
  187–194.
* G. Craciun, *Toric differential inclusions and a proof of the global attractor conjecture*,
  arXiv:1501.02860v3 (September 2026).
* J. Liu and P. Huang, *Global Convergence of Weakly Reversible Deficiency Zero Mass Action
  Systems*, arXiv:2612.13307 (December 2026) — independently assembled the same end-to-end
  statement by bridging `crnt-lean` (`exists_isComplexBalanced`) with Shah–Guo's
  `gac-complex-balanced`. Here both halves live natively inside `crnt-lean`.
-/

open Filter Topology

namespace CRNT
namespace Network

variable {S : Type} [DecidableEq S] [Fintype S]

/-- **Deficiency-Zero Global Attractor Theorem (unique equilibrium + trajectory convergence).**
Every weakly reversible network of deficiency zero, for every choice of positive rate constants
and every positive initial state `x₀`, has a unique positive equilibrium `xbar` in the positive
stoichiometric compatibility class of `x₀`, and every genuine positive forward mass-action
trajectory in that class converges to `xbar`. -/
theorem deficiencyZero_globalAttractor_in_class
    (N : Network S) (hwr : N.WeaklyReversible) (hδ : N.DeficiencyZero)
    (κ : N.RateConstants) {x₀ : Concentration S} (hx₀ : x₀.Positive) :
    ∃ xbar : Concentration S,
      N.StoichCompatible x₀ xbar ∧
      xbar.Positive ∧
      N.IsComplexBalanced κ xbar ∧
      N.IsMassActionSteadyState κ xbar ∧
      (∀ z : Concentration S, N.StoichCompatible x₀ z → z.Positive →
        N.IsMassActionSteadyState κ z → z = xbar) ∧
      N.HasGlobalAttractorProperty κ xbar ∧
      N.PositiveClassTrajectoryConverges κ xbar := by
  obtain ⟨xref, hxref_pos, hxref_cb⟩ := N.exists_isComplexBalanced hwr hδ κ
  obtain ⟨xbar, ⟨hcompat, hxbar_pos⟩, hxbar_cb⟩ :=
    N.exists_isComplexBalanced_in_positiveClass κ hxref_pos hxref_cb hx₀
  obtain ⟨u, hu, hu_uniq⟩ :=
    N.complexBalanced_uniqueGlobalEquilibrium_in_class κ hxref_pos hxref_cb hx₀
  have hxbar_eq_u : xbar = u :=
    hu_uniq xbar ⟨hcompat, hxbar_pos, hxbar_cb.isMassActionSteadyState N κ⟩
  refine ⟨xbar, hcompat, hxbar_pos, hxbar_cb, hxbar_cb.isMassActionSteadyState N κ, ?_,
    N.complexBalanced_globalAttractor κ hxbar_pos hxbar_cb,
    N.complexBalanced_trajectory_converges κ hxbar_pos hxbar_cb⟩
  intro z hz_compat hz_pos hz_ss
  rw [hxbar_eq_u]
  exact hu_uniq z ⟨hz_compat, hz_pos, hz_ss⟩

/-- Direct trajectory-convergence corollary for weakly reversible deficiency-zero networks:
every genuine forward trajectory starting from a positive state `x₀` converges to the unique
positive equilibrium in its stoichiometric compatibility class. -/
theorem deficiencyZero_trajectory_converges
    (N : Network S) (hwr : N.WeaklyReversible) (hδ : N.DeficiencyZero)
    (κ : N.RateConstants) {γ : ℝ → Concentration S} (hγ0 : (γ 0).Positive)
    (hγd : ∀ t, 0 ≤ t → HasDerivAt γ (N.massActionVectorField κ (γ t)) t) :
    ∃ xbar : Concentration S,
      N.StoichCompatible (γ 0) xbar ∧
      xbar.Positive ∧
      N.IsMassActionSteadyState κ xbar ∧
      Tendsto γ atTop (𝓝 xbar) := by
  obtain ⟨xbar, hcompat, hxbar_pos, _, hxbar_ss, _, _, hconv⟩ :=
    N.deficiencyZero_globalAttractor_in_class hwr hδ κ hγ0
  exact ⟨xbar, hcompat, hxbar_pos, hxbar_ss, hconv γ hγ0 hcompat hγd⟩

end Network
end CRNT
