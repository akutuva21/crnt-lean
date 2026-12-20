import CRNT.Design.LongRunOutput

/-! # Dimerization: a single quadratic test controls both time and stationary averages
On x + 2y = 3 the deterministic drift of (x − 1)² is −(4x+6)(x − 1)².
The finite-volume chain has the falling factorial correction for 2X → Y.
-/

noncomputable section
namespace CRNT.Examples.Dimerization
open Dynamical Network Network.StationaryPermanence Set MvPolynomial

def region : Set (Concentration (Fin 2)) :=
  Icc 0 (fun _ => 3) ∩ {x | x 0 + 2 * x 1 = 3}

instance : CompactSpace region := isCompact_iff_compactSpace.mp
  (isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const))

def loss (x : Concentration (Fin 2)) := (x 0 - 1)^2

theorem certificates : Bound net κ region loss 0 ∧ Bound net κ region (-loss) 0 := by
  constructor
  · exact ⟨0,fun x _ => by simp [drift, Dynamical.slope, loss, sq_nonneg]⟩
  refine ⟨(X 0 - 1)^2, fun x hx => ?_⟩
  have he : drift net κ ((X 0 - 1)^2) x = -(4 * x 0 + 6) * loss x := by
    simp [drift, Dynamical.slope, pow_two, Network.massActionVectorField_apply,
      Fin.sum_univ_two, Network.massActionRate, κ, Complex.massActionMonomial,
      Network.reactionVector, Reaction.vector, loss, pderiv_X, Pi.single_apply]
    have heq : x 0 + 2 * x 1 = 3 := hx.2
    linear_combination 2 * (x 0 - 1) * heq
  rw [he, Pi.neg_apply, add_zero]
  have hx0 : 0 ≤ x 0 := hx.1.1 0
  have hl : 0 ≤ loss x := sq_nonneg _
  nlinarith

theorem time_loss : ∃ B : ℝ, ∀ {T : ℝ}, 0 < T → ∀ {x}, Segment net κ region x T →
    |average x T loss| ≤ B / T := by
  simpa using time_bound certificates (by unfold loss; fun_prop)

theorem stationary_loss :
    ∃ B : ℝ, ∀ m : ℕ, ∃ π : (Fin 2 → ℕ) → ℝ,
      InvariantOn net (net.volumeScale κ (m+1 : ℝ) (by positivity)) (fun _ => m+1) π ∧
      |mean (m+1 : ℝ) π loss| ≤ B / (m+1 : ℝ) := by
  have hw : net.WeaklyReversible := by
    intro r
    fin_cases r
    · exact net.reaches_of_reaction 1
    · exact net.reaches_of_reaction 0
  have hc : net.IsConservative := ⟨w,w_inv,w_pos⟩
  obtain ⟨B,hB⟩ := stationary_bound certificates
  refine ⟨B,fun m => ?_⟩
  let V : ℝ := m + 1
  have hv : 0 < V := by unfold V; positivity
  obtain ⟨π,hπ⟩ := exists_invariantOn_of_conservative net (net.volumeScale κ V hv) hw hc
    (fun _ => m+1)
  refine ⟨π,hπ,?_⟩
  have hl : Law net κ region hv π := by
    refine ⟨hπ.1,hπ.2.1,isCMEStationary_of_invariantOn_of_conservative net _ hc hπ,fun n hn => ?_⟩
    have hr := net.weight_of_reachPos _ w_inv (not_not.mp (mt (hπ.2.2.1 n) hn))
    simp [w, Fin.sum_univ_two] at hr
    have he : density V n 0 + 2 * density V n 1 = 3 := by
      unfold density
      field_simp
      unfold V
      linarith
    have hpos : ∀ i, 0 ≤ density V n i := fun i => div_nonneg (Nat.cast_nonneg _) hv.le
    exact ⟨⟨hpos,fun i => by
      change density V n i ≤ 3
      fin_cases i <;> simp <;> linarith [hpos 0,hpos 1]⟩,he⟩
  simpa [V] using hB hv (by unfold V; simp) hl

end CRNT.Examples.Dimerization
