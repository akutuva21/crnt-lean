import CRNT.Stochastic.StationaryPermanence.AnchoredLaw

/-!
# Auxiliary reset-row interface (Step E) and discounted balance identities

Milestone 5 (Part 2) of `docs/stochastic-permanence-plan.md`: defines the clean, self-contained
MIT interface `ResetRowsHypothesis` capturing the Step E auxiliary functions `(D, E)` and switch
rate `λ_sw` from Sharp Concentration Tails (Theorem 3.1 / §3.1), together with the discounted
balance predicate `IsDiscountedBalanced` (unifying `α = 0` CME stationarity and `0 < α ≤ 1`
discounted balance for Step H) and its point-balance and finite-support test identities.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-- Total molecule count `|n|₁ = ∑ q, n q`. -/
def totalMass (n : S → ℕ) : ℕ :=
  ∑ q : S, n q

/-- Auxiliary reset-row test data `(D, E, λ_sw)` at volume `V ≥ 1` and radius `N_tot`
(Step E of `docs/stochastic-permanence-plan.md`). -/
structure ResetRowsData (N : Network S) (κ : N.RateConstants)
    (ρ θ C_exp C_base C_poly : ℝ) (deg_poly : ℕ)
    (V : ℝ) (hV : 0 < V) (N_tot : ℕ) where
  D : (S → ℕ) → ℝ
  E : (S → ℕ) → ℝ
  lam_sw : ℝ
  hD_pos : ∀ n, 0 < D n
  hE_pos : ∀ n, 0 < E n
  hlam_pos : 0 < lam_sw
  hlam_lo : V / (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) ≤ lam_sw
  hlam_hi : lam_sw ≤ (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) * V / Real.exp (Real.sqrt (N_tot : ℝ))
  /-- Perturbed generator inequality (equation 1 of §E) for all `|n|₁ ≤ N_tot`. -/
  hrow : ∀ n : S → ℕ, totalMass n ≤ N_tot →
    ∀ a : N.R → ℝ, (∀ r, 1 - ρ ≤ a r ∧ a r ≤ 1 + ρ) →
      (∑ r : N.R, a r * N.stochasticMassActionRate (N.volumeScale κ V hV) n r *
          (D (N.fireCount n r) - D n)) + lam_sw * (E n - D n) ≤ 0
  /-- Particle-deletion inequality (from equation 2 of §E) for all `|n|₁ ≤ N_tot` and `n q ≥ 1`. -/
  hdel : ∀ n : S → ℕ, totalMass n ≤ N_tot → ∀ q : S, 1 ≤ n q →
    E (Function.update n q (n q - 1)) ≤
      (((Fintype.card S : ℝ) + 2) * (N_tot : ℝ) /
        (((N_tot : ℝ) / V) ^ θ * (n q : ℝ))) * E n
  /-- Lower exponential bound on `E`. -/
  hE_lo : ∀ n : S → ℕ, totalMass n ≤ N_tot →
    (((N_tot : ℝ) / V) ^ θ) ^ (totalMass n) * Real.exp (-C_exp * (N_tot : ℝ)) ≤ E n
  /-- Upper exponential bound on `E`. -/
  hE_hi : ∀ n : S → ℕ, totalMass n ≤ N_tot →
    E n ≤ (C_base * ((N_tot : ℝ) / V) ^ θ) ^ (totalMass n)
  /-- Lower comparison `E / (w * P(N)) ≤ D`. -/
  hD_lo : ∀ n : S → ℕ, totalMass n ≤ N_tot →
    E n / (Real.exp (Real.sqrt (N_tot : ℝ)) * (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly)) ≤ D n
  /-- `w`-independent upper comparison `D ≤ P(N) * E`. -/
  hD_hi : ∀ n : S → ℕ, totalMass n ≤ N_tot →
    D n ≤ (C_poly * ((N_tot : ℝ) + 1) ^ deg_poly) * E n

/-- **Step E hypothesis**: existence of uniform reset-row data `(D, E, λ_sw)` for all `V ≥ 1`
and `N_tot ≥ R_min * V`. -/
def ResetRowsHypothesis (N : Network S) (κ : N.RateConstants) : Prop :=
  ∃ (ρ θ R_min C_exp C_base C_poly : ℝ) (deg_poly : ℕ),
    0 < ρ ∧ ρ ≤ 1 / 2 ∧
    0 < θ ∧ θ < 1 ∧
    2 ≤ R_min ∧
    0 ≤ C_exp ∧ 1 ≤ C_base ∧ 1 ≤ C_poly ∧
    ∀ (V : ℝ) (hV : 1 ≤ V) (N_tot : ℕ), R_min * V ≤ (N_tot : ℝ) →
      Nonempty (ResetRowsData N κ ρ θ C_exp C_base C_poly deg_poly V (by linarith) N_tot)

/-! ### Discounted balance (`α = 0` recovers CME stationarity) -/

/-- Discounted chemical master equation balance `p Q = α (p - δ_o)` at discount `α ≥ 0`.
When `α = 0`, this reduces to `(∀ n, 0 ≤ p n) ∧ N.IsCMEStationary κ p`. -/
def IsDiscountedBalanced (N : Network S) (κ : N.RateConstants)
    (o : S → ℕ) (α : ℝ) (p : (S → ℕ) → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧
  ∀ m : S → ℕ,
    (∑ r : N.R, N.cmeInflow κ p m r) + (if m = o then α else 0) =
      p m * (N.exitRate κ m + α)

theorem isDiscountedBalanced_zero_iff (N : Network S) (κ : N.RateConstants)
    (o : S → ℕ) (p : (S → ℕ) → ℝ) :
    IsDiscountedBalanced N κ o 0 p ↔ (∀ n, 0 ≤ p n) ∧ N.IsCMEStationary κ p := by
  unfold IsDiscountedBalanced IsCMEStationary exitRate
  simp

/-- Single-step point balance for a discounted-balanced law:
`p n * λ_r(n) ≤ p (fireCount n r) * (exitRate (fireCount n r) + α)`. -/
theorem edge_flow_le_discounted (N : Network S) (κ : N.RateConstants)
    {o : S → ℕ} {α : ℝ} {p : (S → ℕ) → ℝ} (hα : 0 ≤ α)
    (hb : IsDiscountedBalanced N κ o α p) {n : S → ℕ} {r : N.R} (hen : N.Enabled n r) :
    p n * N.stochasticMassActionRate κ n r ≤
      p (N.fireCount n r) * (N.exitRate κ (N.fireCount n r) + α) := by
  classical
  have hnn : ∀ s ∈ Finset.univ, 0 ≤ N.cmeInflow κ p (N.fireCount n r) s := by
    intro s _
    unfold cmeInflow
    split
    · exact mul_nonneg (hb.1 _) (N.stochasticMassActionRate_nonneg κ _ _)
    · exact le_rfl
  rw [← hb.2 (N.fireCount n r)]
  have h1 : p n * N.stochasticMassActionRate κ n r ≤
      ∑ s : N.R, N.cmeInflow κ p (N.fireCount n r) s := by
    refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ r))
    simp only [cmeInflow, ite_eq_left (N.target_le_fireCount hen), N.predCount_fireCount hen, le_refl]
  have h2 : 0 ≤ if N.fireCount n r = o then α else 0 := by split_ifs <;> linarith
  linarith

/-- Finite-support test identity for discounted balance: if `f` has finite support, then
`∑' n, p n * observableGenerator κ f n = α * ((∑' n, p n * f n) - f o)`. -/
theorem tsum_mul_observableGenerator_discounted (N : Network S) (κ : N.RateConstants)
    {o : S → ℕ} {α : ℝ} {p : (S → ℕ) → ℝ} (hb : IsDiscountedBalanced N κ o α p)
    (f : (S → ℕ) → ℝ) (hf : {n | f n ≠ 0}.Finite) :
    ∑' n, p n * N.observableGenerator κ f n = α * ((∑' n, p n * f n) - f o) := by
  classical
  have hs1 : ∀ r : N.R, Summable fun n => p n * N.stochasticMassActionRate κ n r * f n := by
    intro r
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun n hn => ?_
    have hfn : f n = 0 := by by_contra hne; exact hn (hf.mem_toFinset.mpr hne)
    rw [hfn, mul_zero]
  have hs2 : ∀ r : N.R,
      Summable fun n => p n * N.stochasticMassActionRate κ n r * f (N.fireCount n r) := by
    intro r
    let S_pre : Finset (S → ℕ) := hf.toFinset.image fun m => N.predCount m r
    refine summable_of_ne_finset_zero (s := S_pre) fun n hn => ?_
    by_cases hen : N.Enabled n r
    · have hfn : f (N.fireCount n r) = 0 := by
        by_contra hne
        exact hn (Finset.mem_image.mpr
          ⟨N.fireCount n r, hf.mem_toFinset.mpr hne, N.predCount_fireCount hen⟩)
      rw [hfn, mul_zero]
    · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hen, mul_zero, zero_mul]
  have hexp : ∀ n, p n * N.observableGenerator κ f n =
      ∑ r, (p n * N.stochasticMassActionRate κ n r * f (N.fireCount n r) -
        p n * N.stochasticMassActionRate κ n r * f n) := fun n => by
    rw [observableGenerator, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  simp_rw [hexp]
  rw [Summable.tsum_finsetSum fun r _ => (hs2 r).sub (hs1 r)]
  simp_rw [fun r => (hs2 r).tsum_sub (hs1 r)]
  rw [Finset.sum_sub_distrib]
  have hre := fun r => N.tsum_mul_rate_fire_eq κ p f r (hs2 r)
  simp_rw [fun r => (hre r).2]
  rw [← Summable.tsum_finsetSum fun r _ => (hre r).1,
    ← Summable.tsum_finsetSum fun r _ => hs1 r]
  have hsub : (∑' m, ∑ r : N.R, f m * N.cmeInflow κ p m r) -
      (∑' m, ∑ r : N.R, p m * N.stochasticMassActionRate κ m r * f m) =
      ∑' m, (∑ r : N.R, f m * N.cmeInflow κ p m r -
        ∑ r : N.R, p m * N.stochasticMassActionRate κ m r * f m) :=
    ((summable_sum fun r _ => (hre r).1).tsum_sub (summable_sum fun r _ => hs1 r)).symm
  rw [hsub]
  have hpt : ∀ m, (∑ r : N.R, f m * N.cmeInflow κ p m r -
      ∑ r : N.R, p m * N.stochasticMassActionRate κ m r * f m) =
      α * (p m * f m) - (if m = o then α * f o else 0) := by
    intro m
    have hbal := hb.2 m
    have hlhs : ∑ r : N.R, f m * N.cmeInflow κ p m r = f m * ∑ r : N.R, N.cmeInflow κ p m r :=
      (Finset.mul_sum _ _ _).symm
    have hrhs : ∑ r : N.R, p m * N.stochasticMassActionRate κ m r * f m =
        f m * (p m * N.exitRate κ m) := by
      unfold exitRate
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [hlhs, hrhs]
    split_ifs with hmo
    · subst hmo
      rw [ite_eq_left rfl] at hbal
      have hmul := congrArg (f m * ·) hbal
      linarith
    · rw [ite_eq_right hmo, add_zero] at hbal
      have hmul := congrArg (f m * ·) hbal
      linarith
  simp_rw [hpt]
  have hspf : Summable fun m => α * (p m * f m) := by
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun m hm => ?_
    have hfm : f m = 0 := by by_contra hne; exact hm (hf.mem_toFinset.mpr hne)
    rw [hfm, mul_zero, mul_zero]
  have hsδ : Summable fun m => if m = o then α * f o else 0 :=
    summable_of_ne_finset_zero (s := {o}) fun m hm => by
      rw [Finset.mem_singleton] at hm; simp [hm]
  rw [hspf.tsum_sub hsδ, tsum_mul_left, tsum_eq_single o (fun m hm => ite_eq_right hm),
    ite_eq_left rfl]
  ring

/-- Centered version: if `F` equals `H` outside a finite set, then
`∑' n, p n * observableGenerator κ F n = α * ((∑' n, p n * (F n - H)) - (F o - H))`. -/
theorem tsum_mul_observableGenerator_discounted_const (N : Network S) (κ : N.RateConstants)
    {o : S → ℕ} {α : ℝ} {p : (S → ℕ) → ℝ} (hb : IsDiscountedBalanced N κ o α p)
    (F : (S → ℕ) → ℝ) (H : ℝ) (hfin : {n | F n ≠ H}.Finite) :
    ∑' n, p n * N.observableGenerator κ F n = α * ((∑' n, p n * (F n - H)) - (F o - H)) := by
  have hsupp : {n | F n - H ≠ 0}.Finite := by
    convert hfin using 1; ext n; simp [sub_ne_zero]
  have h := tsum_mul_observableGenerator_discounted N κ hb (fun n => F n - H) hsupp
  simpa [observableGenerator_sub_const] using h

end CRNT.Network.StationaryPermanence
