import CRNT.Core
import CRNT.Kinetics.MassAction
import Mathlib.Topology.Order.IntermediateValue

/-!
# BKK-Tight Five Steady States in `(3, 8, 3)` and Minimal Four Steady States in `(3, 7, 3)` Quadratic Zero-One CRNs

Independent MIT-licensed Lean 4 formalization in `crnt-lean`'s `CRNT.Network` API of the two
witness networks introduced by:

* I. Besevic, *BKK-Tight Tristability in a `(3, 8, 3)` Network and Minimal Four-State Dynamics in
  `(3, 7, 3)` Quadratic Zero-One Reaction Networks* (December 2026),
* building on X. Tang and Z. Zhang, *Multistability in minimal `(3, 6, 3)` quadratic zero-one
  chemical reaction networks*, arXiv:2608.01116 (August 2026), which showed no `(3, 6, 3)` network
  admits more than 3 positive steady states despite the BKK upper bound of 5.

Both proofs below are original: they express `(x₂, x₃)` linearly in `x₁` from the second and third
mass-action balance equations, substitute into the first balance to obtain the exact univariate
polynomial (`P5` of degree 5 for `(3, 8, 3)` and `P4` of degree 4 for `(3, 7, 3)`), and apply
`intermediate_value_Icc` on disjoint rational intervals where the denominators are strictly positive.
-/

namespace CRNT.Examples.ZeroOneTristability

abbrev Sp := Fin 3

def c0 : Complex Sp := ![0, 0, 0]
def c1 : Complex Sp := ![1, 0, 0]
def c2 : Complex Sp := ![0, 1, 0]
def c3 : Complex Sp := ![0, 0, 1]
def c12 : Complex Sp := ![1, 1, 0]
def c13 : Complex Sp := ![1, 0, 1]
def c23 : Complex Sp := ![0, 1, 1]
def c123 : Complex Sp := ![1, 1, 1]

/-! ## Part 1: BKK-Tight `(3, 8, 3)` Network with Five Distinct Positive Steady States -/

namespace Net383

/-- The 8-reaction, 3-species quadratic zero-one network:
* `0`: `0 → X₁`              (rate 6)
* `1`: `X₁ → X₁ + X₂ + X₃`   (rate 1)
* `2`: `X₂ → 0`              (rate 7)
* `3`: `X₃ → X₂`             (rate 150)
* `4`: `X₁ + X₂ → X₃`        (rate 219)
* `5`: `X₁ + X₂ → X₂ + X₃`   (rate 116)
* `6`: `X₁ + X₃ → X₁`        (rate 225)
* `7`: `X₂ + X₃ → X₁+X₂+X₃`  (rate 21) -/
def N : Network Sp where
  R := Fin 8
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => ⟨c0, c1⟩
    | 1 => ⟨c1, c123⟩
    | 2 => ⟨c2, c0⟩
    | 3 => ⟨c3, c2⟩
    | 4 => ⟨c12, c3⟩
    | 5 => ⟨c12, c23⟩
    | 6 => ⟨c13, c1⟩
    | 7 => ⟨c23, c123⟩

def κ : N.RateConstants where
  k := fun (r : Fin 8) => match r with
    | 0 => 6
    | 1 => 1
    | 2 => 7
    | 3 => 150
    | 4 => 219
    | 5 => 116
    | 6 => 225
    | 7 => 21
  positive := fun (r : Fin 8) => by fin_cases r <;> norm_num

lemma field_0 (x : Concentration Sp) :
    N.massActionVectorField κ x 0 = 6 - 335 * x 0 * x 1 + 21 * x 1 * x 2 := by
  change ∑ r : Fin 8, N.massActionRate κ r x * N.reactionVector r 0 = _
  rw [Fin.sum_univ_eight]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

lemma field_1 (x : Concentration Sp) :
    N.massActionVectorField κ x 1 = x 0 - 7 * x 1 + 150 * x 2 - 219 * x 0 * x 1 := by
  change ∑ r : Fin 8, N.massActionRate κ r x * N.reactionVector r 1 = _
  rw [Fin.sum_univ_eight]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

lemma field_2 (x : Concentration Sp) :
    N.massActionVectorField κ x 2 = x 0 - 150 * x 2 + 335 * x 0 * x 1 - 225 * x 0 * x 2 := by
  change ∑ r : Fin 8, N.massActionRate κ r x * N.reactionVector r 2 = _
  rw [Fin.sum_univ_eight]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

/-- Quadratic denominator `D(t) = 657 t² - 211 t + 14` of the linear elimination for `(x₂, x₃)`. -/
def D (t : ℝ) : ℝ := 657 * t ^ 2 - 211 * t + 14

/-- Exact quintic steady-state polynomial in `x₁`. -/
def P5 (t : ℝ) : ℝ :=
  16507125 * t ^ 5 - 48050859 * t ^ 4 + 34855691 * t ^ 3 - 8968746 * t ^ 2 + 886200 * t - 29400

noncomputable def x2Of (t : ℝ) : ℝ := t * (3 * t + 4) / D t
noncomputable def x3Of (t : ℝ) : ℝ := t * (554 * t + 7) / (75 * D t)
noncomputable def stateOf (t : ℝ) : Concentration Sp := ![t, x2Of t, x3Of t]

lemma D_pos_of_le (t : ℝ) (ht : t ≤ 233 / 2500) : 0 < D t := by
  unfold D
  nlinarith [sq_nonneg (t - 233 / 2500)]

lemma D_pos_of_ge (t : ℝ) (ht : 57 / 250 ≤ t) : 0 < D t := by
  unfold D
  nlinarith [sq_nonneg (t - 57 / 250)]

lemma steadyState_of_root {t : ℝ} (ht : 0 < t) (hD : 0 < D t) (hP : P5 t = 0) :
    (stateOf t).Positive ∧ N.IsMassActionSteadyState κ (stateOf t) := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i
    · simpa [stateOf] using ht
    · simpa [stateOf, x2Of] using div_pos (mul_pos ht (by linarith)) hD
    · simpa [stateOf, x3Of] using div_pos (mul_pos ht (by linarith)) (by linarith)
  · intro i; fin_cases i <;> dsimp only
    · change N.massActionVectorField κ (stateOf t) 0 = 0
      rw [field_0]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      have hDne : D t ≠ 0 := hD.ne'
      have hid :
          6 - 335 * t * (t * (3 * t + 4) / D t) +
            21 * (t * (3 * t + 4) / D t) * (t * (554 * t + 7) / (75 * D t)) =
          -(P5 t) / (25 * (D t) ^ 2) := by
        field_simp [hDne]
        unfold P5 D
        ring
      rw [hid, hP]
      simp
    · change N.massActionVectorField κ (stateOf t) 1 = 0
      rw [field_1]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      have hDne : D t ≠ 0 := hD.ne'
      field_simp [hDne]
      unfold D
      ring
    · change N.massActionVectorField κ (stateOf t) 2 = 0
      rw [field_2]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      have hDne : D t ≠ 0 := hD.ne'
      field_simp [hDne]
      unfold D
      ring

private lemma P5_continuous : Continuous P5 := by
  unfold P5; continuity

private lemma exists_root_Ioo_neg_pos {a b : ℝ} (hab : a < b)
    (ha : P5 a < 0) (hb : 0 < P5 b) :
    ∃ t ∈ Set.Ioo a b, P5 t = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P5 a) (P5 b) := ⟨ha.le, hb.le⟩
  obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc hab.le P5_continuous.continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, ht0⟩
  · rcases lt_or_eq_of_le htIcc.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht0; linarith
  · rcases lt_or_eq_of_le htIcc.2 with h | h
    · exact h
    · exfalso; rw [h] at ht0; linarith

private lemma exists_root_Ioo_pos_neg {a b : ℝ} (hab : a < b)
    (ha : 0 < P5 a) (hb : P5 b < 0) :
    ∃ t ∈ Set.Ioo a b, P5 t = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P5 b) (P5 a) := ⟨hb.le, ha.le⟩
  obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc' hab.le P5_continuous.continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, ht0⟩
  · rcases lt_or_eq_of_le htIcc.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht0; linarith
  · rcases lt_or_eq_of_le htIcc.2 with h | h
    · exact h
    · exfalso; rw [h] at ht0; linarith

/-- **BKK-Tight Five Positive Steady States in `(3, 8, 3)`** (Besevic 2026):
The 8-reaction, 3-species quadratic zero-one network `Net383.N` with integer rates `κ`
admits five strictly ordered (hence pairwise distinct) positive steady states, attaining
the exact BKK upper bound of 5. -/
theorem exists_five_positiveSteadyStates :
    ∃ e : Fin 5 → Concentration Sp,
      (∀ i, (e i).Positive ∧ N.IsMassActionSteadyState κ (e i)) ∧
      StrictMono (fun i => e i 0) := by
  obtain ⟨t0, ht0, hP0⟩ := exists_root_Ioo_neg_pos (a := 7/100) (b := 17/200)
    (by norm_num) (by unfold P5; norm_num) (by unfold P5; norm_num)
  obtain ⟨t1, ht1, hP1⟩ := exists_root_Ioo_pos_neg (a := 17/200) (b := 233/2500)
    (by norm_num) (by unfold P5; norm_num) (by unfold P5; norm_num)
  obtain ⟨t2, ht2, hP2⟩ := exists_root_Ioo_neg_pos (a := 57/250) (b := 3/10)
    (by norm_num) (by unfold P5; norm_num) (by unfold P5; norm_num)
  obtain ⟨t3, ht3, hP3⟩ := exists_root_Ioo_pos_neg (a := 3/10) (b := 1)
    (by norm_num) (by unfold P5; norm_num) (by unfold P5; norm_num)
  obtain ⟨t4, ht4, hP4⟩ := exists_root_Ioo_neg_pos (a := 1) (b := 3)
    (by norm_num) (by unfold P5; norm_num) (by unfold P5; norm_num)
  refine ⟨![stateOf t0, stateOf t1, stateOf t2, stateOf t3, stateOf t4], ?_, ?_⟩
  · intro i; fin_cases i
    · exact steadyState_of_root (by linarith [ht0.1]) (D_pos_of_le t0 (by linarith [ht0.2])) hP0
    · exact steadyState_of_root (by linarith [ht1.1]) (D_pos_of_le t1 ht1.2.le) hP1
    · exact steadyState_of_root (by linarith [ht2.1]) (D_pos_of_ge t2 ht2.1.le) hP2
    · exact steadyState_of_root (by linarith [ht3.1]) (D_pos_of_ge t3 (by linarith [ht3.1])) hP3
    · exact steadyState_of_root (by linarith [ht4.1]) (D_pos_of_ge t4 (by linarith [ht4.1])) hP4
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [stateOf] <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2, ht4.1, ht4.2]

end Net383

/-! ## Part 2: Minimal `(3, 7, 3)` Network with Four Distinct Positive Steady States -/

namespace Net373

/-- The 7-reaction, 3-species quadratic zero-one network:
* `0`: `0 → X₁ + X₂ + X₃`        (rate 724)
* `1`: `X₁ → X₂ + X₃`            (rate 4959)
* `2`: `X₂ → X₃`                 (rate 41)
* `3`: `X₃ → 0`                  (rate 17147)
* `4`: `X₁ + X₂ → 0`             (rate 9)
* `5`: `X₁ + X₃ → X₁ + X₂ + X₃`  (rate 50)
* `6`: `X₂ + X₃ → X₁ + X₂ + X₃`  (rate 55) -/
def N : Network Sp where
  R := Fin 7
  decEqR := inferInstance
  fintypeR := inferInstance
  reaction
    | 0 => ⟨c0, c123⟩
    | 1 => ⟨c1, c23⟩
    | 2 => ⟨c2, c3⟩
    | 3 => ⟨c3, c0⟩
    | 4 => ⟨c12, c0⟩
    | 5 => ⟨c13, c123⟩
    | 6 => ⟨c23, c123⟩

def κ : N.RateConstants where
  k := fun (r : Fin 7) => match r with
    | 0 => 724
    | 1 => 4959
    | 2 => 41
    | 3 => 17147
    | 4 => 9
    | 5 => 50
    | 6 => 55
  positive := fun (r : Fin 7) => by fin_cases r <;> norm_num

lemma field_0 (x : Concentration Sp) :
    N.massActionVectorField κ x 0 = 724 - 4959 * x 0 - 9 * x 0 * x 1 + 55 * x 1 * x 2 := by
  change ∑ r : Fin 7, N.massActionRate κ r x * N.reactionVector r 0 = _
  rw [Fin.sum_univ_seven]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

lemma field_1 (x : Concentration Sp) :
    N.massActionVectorField κ x 1 = 724 + 4959 * x 0 - 41 * x 1 - 9 * x 0 * x 1 + 50 * x 0 * x 2 := by
  change ∑ r : Fin 7, N.massActionRate κ r x * N.reactionVector r 1 = _
  rw [Fin.sum_univ_seven]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

lemma field_2 (x : Concentration Sp) :
    N.massActionVectorField κ x 2 = 724 + 4959 * x 0 + 41 * x 1 - 17147 * x 2 := by
  change ∑ r : Fin 7, N.massActionRate κ r x * N.reactionVector r 2 = _
  rw [Fin.sum_univ_seven]
  simp [Network.massActionRate, Network.reactionVector,
    Complex.massActionMonomial, κ, N, c0, c1, c2, c3, c12, c13, c23, c123, Fin.prod_univ_three]
  ring

/-- Linear denominator `D(t) = 152273 t + 703027`, strictly positive for all `t > 0`. -/
def D (t : ℝ) : ℝ := 152273 * t + 703027

/-- Exact quartic steady-state polynomial in `x₁`. -/
def P4 (t : ℝ) : ℝ :=
  268839291600 * t ^ 4 - 18684221993757 * t ^ 3 + 364112408918833 * t ^ 2 -
    1814641567426227 * t + 398370887898516

noncomputable def x2Of (t : ℝ) : ℝ := (50 * t + 17147) * (4959 * t + 724) / D t
noncomputable def x3Of (t : ℝ) : ℝ := (9 * t + 82) * (4959 * t + 724) / D t
noncomputable def stateOf (t : ℝ) : Concentration Sp := ![t, x2Of t, x3Of t]

lemma steadyState_of_root {t : ℝ} (ht : 0 < t) (hP : P4 t = 0) :
    (stateOf t).Positive ∧ N.IsMassActionSteadyState κ (stateOf t) := by
  have hD : 0 < D t := by unfold D; linarith
  have hDne : D t ≠ 0 := hD.ne'
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i
    · simpa [stateOf] using ht
    · simpa [stateOf, x2Of] using div_pos (mul_pos (by linarith) (by linarith)) hD
    · simpa [stateOf, x3Of] using div_pos (mul_pos (by linarith) (by linarith)) hD
  · intro i; fin_cases i <;> dsimp only
    · change N.massActionVectorField κ (stateOf t) 0 = 0
      rw [field_0]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      have hid :
          724 - 4959 * t - 9 * t * ((50 * t + 17147) * (4959 * t + 724) / D t) +
            55 * ((50 * t + 17147) * (4959 * t + 724) / D t) *
              ((9 * t + 82) * (4959 * t + 724) / D t) =
          P4 t / (D t) ^ 2 := by
        field_simp [hDne]
        unfold P4 D
        ring
      rw [hid, hP]
      simp
    · change N.massActionVectorField κ (stateOf t) 1 = 0
      rw [field_1]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      field_simp [hDne]
      unfold D
      ring
    · change N.massActionVectorField κ (stateOf t) 2 = 0
      rw [field_2]
      simp only [stateOf, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.cons_val_two, Matrix.tail_cons, x2Of, x3Of]
      field_simp [hDne]
      unfold D
      ring

private lemma P4_continuous : Continuous P4 := by
  unfold P4; continuity

private lemma exists_root_Ioo_pos_neg {a b : ℝ} (hab : a < b)
    (ha : 0 < P4 a) (hb : P4 b < 0) :
    ∃ t ∈ Set.Ioo a b, P4 t = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P4 b) (P4 a) := ⟨hb.le, ha.le⟩
  obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc' hab.le P4_continuous.continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, ht0⟩
  · rcases lt_or_eq_of_le htIcc.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht0; linarith
  · rcases lt_or_eq_of_le htIcc.2 with h | h
    · exact h
    · exfalso; rw [h] at ht0; linarith

private lemma exists_root_Ioo_neg_pos {a b : ℝ} (hab : a < b)
    (ha : P4 a < 0) (hb : 0 < P4 b) :
    ∃ t ∈ Set.Ioo a b, P4 t = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (P4 a) (P4 b) := ⟨ha.le, hb.le⟩
  obtain ⟨t, htIcc, ht0⟩ := intermediate_value_Icc hab.le P4_continuous.continuousOn hmem
  refine ⟨t, ⟨?_, ?_⟩, ht0⟩
  · rcases lt_or_eq_of_le htIcc.1 with h | h
    · exact h
    · exfalso; rw [← h] at ht0; linarith
  · rcases lt_or_eq_of_le htIcc.2 with h | h
    · exact h
    · exfalso; rw [h] at ht0; linarith

/-- **Minimal Four Positive Steady States in `(3, 7, 3)`** (Besevic 2026; Tang–Zhang `arXiv:2608.01116`):
The 7-reaction, 3-species quadratic zero-one network `Net373.N` with integer rates `κ`
admits four strictly ordered (hence pairwise distinct) positive steady states. -/
theorem exists_four_positiveSteadyStates :
    ∃ e : Fin 4 → Concentration Sp,
      (∀ i, (e i).Positive ∧ N.IsMassActionSteadyState κ (e i)) ∧
      StrictMono (fun i => e i 0) := by
  obtain ⟨t0, ht0, hP0⟩ := exists_root_Ioo_pos_neg (a := 1/10) (b := 1)
    (by norm_num) (by unfold P4; norm_num) (by unfold P4; norm_num)
  obtain ⟨t1, ht1, hP1⟩ := exists_root_Ioo_neg_pos (a := 1) (b := 10)
    (by norm_num) (by unfold P4; norm_num) (by unfold P4; norm_num)
  obtain ⟨t2, ht2, hP2⟩ := exists_root_Ioo_pos_neg (a := 10) (b := 30)
    (by norm_num) (by unfold P4; norm_num) (by unfold P4; norm_num)
  obtain ⟨t3, ht3, hP3⟩ := exists_root_Ioo_neg_pos (a := 30) (b := 50)
    (by norm_num) (by unfold P4; norm_num) (by unfold P4; norm_num)
  refine ⟨![stateOf t0, stateOf t1, stateOf t2, stateOf t3], ?_, ?_⟩
  · intro i; fin_cases i
    · exact steadyState_of_root (by linarith [ht0.1]) hP0
    · exact steadyState_of_root (by linarith [ht1.1]) hP1
    · exact steadyState_of_root (by linarith [ht2.1]) hP2
    · exact steadyState_of_root (by linarith [ht3.1]) hP3
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [stateOf] <;> linarith [ht0.1, ht0.2, ht1.1, ht1.2, ht2.1, ht2.2, ht3.1, ht3.2]

end Net373

end CRNT.Examples.ZeroOneTristability
