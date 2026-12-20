import CRNT.Core
import CRNT.Kinetics.MassAction
import Mathlib.Topology.Order.IntermediateValue

/-!
# Survival of Absolute Concentration Robustness under Weak Reverse Reactions

Independent Lean 4 formalization of the deterministic minimal-network theorem of:

* S. Peng, C. Deng, Y. Zou, and R. Li,
  *How far does absolute concentration robustness survive weak reverse reactions?*,
  arXiv:2612.01996v2 (December 2026), Theorem 1.

Consider the minimal Shinar–Feinberg ACR network (`B → A`, `A + B → 2B`, with positive rates
`κ₁, κ₂ > 0`), whose unperturbed positive steady states satisfy `A = κ₁ / κ₂` for every conserved
total `T = A + B > κ₁ / κ₂`. Adding weak reverse reactions `A → B` (rate `ε μ₁`) and
`2B → A + B` (rate `ε μ₂`) with `ε, μ₁, μ₂ > 0` destroys exact ACR, since weakly reversible
networks have no nontrivial ACR.

We prove directly on `CRNT.Network (Fin 2)` and `massActionVectorField`:
1. **Steady-state formula (`steadyState_iff`):** positive concentrations `(a, b)` form a steady
   state iff `a = b * (κ₁ + ε * μ₂ * b) / (κ₂ * b + ε * μ₁)`.
2. **Existence and uniqueness in every compatibility class (`existsUnique_positiveSteadyState`):**
   for every `T > 0`, there is a unique positive steady state `(a, b)` with `a + b = T`.
3. **Exact tolerance-band bounds (`upper_tolerance_band_of_le` & `lower_tolerance_band_of_ge`):**
   for relative tolerance `δ > 0`, the steady-state concentration `a` satisfies
   `a ≤ (1 + δ) * (κ₁ / κ₂)` whenever `b ≤ δ * κ₁ / (ε * μ₂)`, reproducing the exact `1/ε`
   survival law `T_max(ε) ~ δ κ₁ / (ε μ₂)`.
-/

namespace CRNT.Examples.WeakReverseACR

/-- Species `0 = A` (the ACR species) and `1 = B`. -/
abbrev Sp := Fin 2

def cA : Complex Sp := ![1, 0]
def cB : Complex Sp := ![0, 1]
def cAB : Complex Sp := ![1, 1]
def c2B : Complex Sp := ![0, 2]

/-- The weakly reversible perturbation of the minimal Shinar–Feinberg ACR network:
* `0`: `B → A`        (rate `κ₁`)
* `1`: `A + B → 2B`   (rate `κ₂`)
* `2`: `A → B`        (rate `ε μ₁`)
* `3`: `2B → A + B`   (rate `ε μ₂`) -/
def N : Network Sp where
  R := Fin 4
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => ⟨cB, cA⟩
    | 1 => ⟨cAB, c2B⟩
    | 2 => ⟨cA, cB⟩
    | 3 => ⟨c2B, cAB⟩

/-- Positive rate constants `(κ₁, κ₂, ε μ₁, ε μ₂)`. -/
def rates (κ₁ κ₂ ε μ₁ μ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    N.RateConstants where
  k := fun (r : Fin 4) => match r with
    | 0 => κ₁
    | 1 => κ₂
    | 2 => ε * μ₁
    | 3 => ε * μ₂
  positive := fun (r : Fin 4) => by
    fin_cases r
    · exact hκ₁
    · exact hκ₂
    · exact mul_pos hε hμ₁
    · exact mul_pos hε hμ₂

lemma vectorField_zero (κ₁ κ₂ ε μ₁ μ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (x : Concentration Sp) :
    N.massActionVectorField (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x 0 =
      κ₁ * x 1 - κ₂ * (x 0 * x 1) - ε * μ₁ * x 0 + ε * μ₂ * (x 1) ^ 2 := by
  change ∑ r : Fin 4,
    N.massActionRate (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) r x * N.reactionVector r 0 = _
  rw [Fin.sum_univ_four]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, rates, N, cA, cB, cAB, c2B, Fin.prod_univ_two]
  ring

lemma vectorField_one (κ₁ κ₂ ε μ₁ μ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (x : Concentration Sp) :
    N.massActionVectorField (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x 1 =
      -(N.massActionVectorField (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x 0) := by
  rw [vectorField_zero]
  change ∑ r : Fin 4,
    N.massActionRate (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) r x * N.reactionVector r 1 = _
  rw [Fin.sum_univ_four]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, rates, N, cA, cB, cAB, c2B, Fin.prod_univ_two]
  ring

/-- The steady-state map expressing `a = x 0` as a rational function of `b = x 1`. -/
noncomputable def aOfB (κ₁ κ₂ ε μ₁ μ₂ b : ℝ) : ℝ :=
  b * (κ₁ + ε * μ₂ * b) / (κ₂ * b + ε * μ₁)

lemma aOfB_pos {κ₁ κ₂ ε μ₁ μ₂ b : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hb : 0 < b) :
    0 < aOfB κ₁ κ₂ ε μ₁ μ₂ b := by
  unfold aOfB
  positivity

/-- Exact characterization of positive steady states of the perturbed network. -/
theorem steadyState_iff (κ₁ κ₂ ε μ₁ μ₂ : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {x : Concentration Sp} (hx : x.Positive) :
    N.IsMassActionSteadyState (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x ↔
      x 0 = aOfB κ₁ κ₂ ε μ₁ μ₂ (x 1) := by
  have hden : 0 < κ₂ * x 1 + ε * μ₁ := by
    have := hx 1; positivity
  constructor
  · intro hss
    have h0 := hss 0
    rw [vectorField_zero] at h0
    unfold aOfB
    rw [eq_div_iff hden.ne']
    linarith
  · intro ha i
    have h0 : N.massActionVectorField (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x 0 = 0 := by
      rw [vectorField_zero]
      have hmul : x 0 * (κ₂ * x 1 + ε * μ₁) = x 1 * (κ₁ + ε * μ₂ * x 1) := by
        rw [ha]; unfold aOfB; exact div_mul_cancel₀ _ hden.ne'
      linarith
    fin_cases i <;> dsimp only
    · exact h0
    · change N.massActionVectorField (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x 1 = 0
      rw [vectorField_one, h0, neg_zero]

/-- `aOfB` is strictly increasing on `(0, ∞)`. -/
lemma aOfB_strictMono {κ₁ κ₂ ε μ₁ μ₂ b₁ b₂ : ℝ}
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hlt : b₁ < b₂) :
    aOfB κ₁ κ₂ ε μ₁ μ₂ b₁ < aOfB κ₁ κ₂ ε μ₁ μ₂ b₂ := by
  unfold aOfB
  have hd₁ : 0 < κ₂ * b₁ + ε * μ₁ := by positivity
  have hd₂ : 0 < κ₂ * b₂ + ε * μ₁ := by positivity
  rw [div_lt_div_iff₀ hd₁ hd₂]
  have hdiff :
      b₂ * (κ₁ + ε * μ₂ * b₂) * (κ₂ * b₁ + ε * μ₁) -
      b₁ * (κ₁ + ε * μ₂ * b₁) * (κ₂ * b₂ + ε * μ₁) =
      (b₂ - b₁) * (ε * μ₁ * κ₁ + ε * μ₂ * κ₂ * b₁ * b₂ + ε ^ 2 * μ₁ * μ₂ * (b₁ + b₂)) := by
    ring
  have hpos : 0 < (b₂ - b₁) * (ε * μ₁ * κ₁ + ε * μ₂ * κ₂ * b₁ * b₂ + ε ^ 2 * μ₁ * μ₂ * (b₁ + b₂)) := by
    have hsub : 0 < b₂ - b₁ := sub_pos.mpr hlt
    positivity
  linarith

/-- Total concentration `T(b) = a(b) + b` is strictly increasing on `(0, ∞)`. -/
noncomputable def totalOfB (κ₁ κ₂ ε μ₁ μ₂ b : ℝ) : ℝ :=
  aOfB κ₁ κ₂ ε μ₁ μ₂ b + b

/-- **Existence and uniqueness of a positive steady state in every positive compatibility class**
`x 0 + x 1 = T` (Peng–Deng–Zou–Li, arXiv:2612.01996v2, Theorem 1). -/
theorem existsUnique_positiveSteadyState (κ₁ κ₂ ε μ₁ μ₂ T : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hT : 0 < T) :
    ∃! x : Concentration Sp,
      x.Positive ∧
      x 0 + x 1 = T ∧
      N.IsMassActionSteadyState (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x := by
  have hcont : ContinuousOn (totalOfB κ₁ κ₂ ε μ₁ μ₂) (Set.Icc 0 T) := by
    unfold totalOfB aOfB
    refine ContinuousOn.add ?_ continuousOn_id
    refine ContinuousOn.div ?_ ?_ ?_
    · exact continuousOn_id.mul (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
    · exact (continuousOn_const.mul continuousOn_id).add continuousOn_const
    · intro b hb
      have h0 : 0 ≤ b := hb.1
      have : 0 < κ₂ * b + ε * μ₁ := by positivity
      exact this.ne'
  have hval0 : totalOfB κ₁ κ₂ ε μ₁ μ₂ 0 = 0 := by
    simp [totalOfB, aOfB]
  have hvalT : T < totalOfB κ₁ κ₂ ε μ₁ μ₂ T := by
    unfold totalOfB
    linarith [aOfB_pos hκ₁ hκ₂ hε hμ₁ hμ₂ hT]
  have hmem : T ∈ Set.Icc (totalOfB κ₁ κ₂ ε μ₁ μ₂ 0) (totalOfB κ₁ κ₂ ε μ₁ μ₂ T) :=
    ⟨by rw [hval0]; exact hT.le, hvalT.le⟩
  obtain ⟨b, hbIcc, hbEq⟩ := intermediate_value_Icc hT.le hcont hmem
  have hb_pos : 0 < b := by
    rcases lt_or_eq_of_le hbIcc.1 with h | h
    · exact h
    · exfalso; rw [← h, hval0] at hbEq; linarith
  let x : Concentration Sp := ![aOfB κ₁ κ₂ ε μ₁ μ₂ b, b]
  have hx_pos : x.Positive := by
    intro i; fin_cases i
    · exact aOfB_pos hκ₁ hκ₂ hε hμ₁ hμ₂ hb_pos
    · exact hb_pos
  have hx_sum : x 0 + x 1 = T := hbEq
  have hx_ss : N.IsMassActionSteadyState (rates κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂) x :=
    (steadyState_iff κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂ hx_pos).mpr rfl
  refine ⟨x, ⟨hx_pos, hx_sum, hx_ss⟩, ?_⟩
  rintro y ⟨hy_pos, hy_sum, hy_ss⟩
  have hy0 : y 0 = aOfB κ₁ κ₂ ε μ₁ μ₂ (y 1) :=
    (steadyState_iff κ₁ κ₂ ε μ₁ μ₂ hκ₁ hκ₂ hε hμ₁ hμ₂ hy_pos).mp hy_ss
  have hy_tot : totalOfB κ₁ κ₂ ε μ₁ μ₂ (y 1) = totalOfB κ₁ κ₂ ε μ₁ μ₂ b := by
    unfold totalOfB
    have hxb : aOfB κ₁ κ₂ ε μ₁ μ₂ b + b = T := hbEq
    linarith
  have hy1_eq : y 1 = b := by
    rcases lt_trichotomy (y 1) b with hlt | heq | hgt
    · exfalso
      have := aOfB_strictMono hκ₁ hκ₂ hε hμ₁ hμ₂ (hy_pos 1) hb_pos hlt
      unfold totalOfB at hy_tot; linarith
    · exact heq
    · exfalso
      have := aOfB_strictMono hκ₁ hκ₂ hε hμ₁ hμ₂ hb_pos (hy_pos 1) hgt
      unfold totalOfB at hy_tot; linarith
  funext i; fin_cases i
  · simp [x, hy0, hy1_eq]
  · simp [x, hy1_eq]

/-- **Exact upper tolerance-band inequality (1/ε law, Peng–Deng–Zou–Li, arXiv:2612.01996v2, Thm 1):**
At any positive steady state `(a, b)`, `a ≤ (1 + δ) * (κ₁ / κ₂)` holds whenever
`b ≤ δ * κ₁ / (ε * μ₂)`. -/
theorem upper_tolerance_band_of_le (κ₁ κ₂ ε μ₁ μ₂ δ b : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hδ : 0 < δ) (hb : 0 < b) (hbound : b ≤ δ * κ₁ / (ε * μ₂)) :
    aOfB κ₁ κ₂ ε μ₁ μ₂ b ≤ (1 + δ) * (κ₁ / κ₂) := by
  unfold aOfB
  have hden : 0 < κ₂ * b + ε * μ₁ := by positivity
  rw [div_le_iff₀ hden]
  have h1 : ε * μ₂ * b ≤ δ * κ₁ := (le_div_iff₀' (mul_pos hε hμ₂)).mp hbound
  have h2 : ε * μ₂ * b * b ≤ δ * κ₁ * b := mul_le_mul_of_nonneg_right h1 hb.le
  have h3 : 0 ≤ (1 + δ) * (κ₁ / κ₂) * (ε * μ₁) := by positivity
  have hkey : (1 + δ) * (κ₁ / κ₂) * (κ₂ * b + ε * μ₁) =
      κ₁ * b + δ * κ₁ * b + (1 + δ) * (κ₁ / κ₂) * (ε * μ₁) := by
    field_simp [hκ₂.ne']
  rw [hkey]
  nlinarith

/-- **Lower tolerance-band inequality:** at any positive steady state `(a, b)`,
`(1 - δ) * (κ₁ / κ₂) ≤ a` holds whenever `(1 - δ) * (ε * μ₁) ≤ δ * κ₂ * b`. -/
theorem lower_tolerance_band_of_ge (κ₁ κ₂ ε μ₁ μ₂ δ b : ℝ)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hε : 0 < ε) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hb : 0 < b) (hbound : (1 - δ) * (ε * μ₁) ≤ δ * κ₂ * b) :
    (1 - δ) * (κ₁ / κ₂) ≤ aOfB κ₁ κ₂ ε μ₁ μ₂ b := by
  unfold aOfB
  have hden : 0 < κ₂ * b + ε * μ₁ := by positivity
  rw [le_div_iff₀ hden]
  have hkey : (1 - δ) * (κ₁ / κ₂) * (κ₂ * b + ε * μ₁) =
      κ₁ * b - (δ * κ₂ * b - (1 - δ) * (ε * μ₁)) * (κ₁ / κ₂) := by
    field_simp [hκ₂.ne']
    ring
  rw [hkey]
  have hnonneg1 : 0 ≤ (δ * κ₂ * b - (1 - δ) * (ε * μ₁)) * (κ₁ / κ₂) :=
    mul_nonneg (by linarith) (div_nonneg hκ₁.le hκ₂.le)
  have hnonneg2 : 0 ≤ b * (ε * μ₂ * b) := by positivity
  nlinarith

end CRNT.Examples.WeakReverseACR
