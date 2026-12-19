import CRNT.Design.RatioClosure
import CRNT.Design.MaxRPA
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signed activity rows, reaction edits and dynamics

The species covector q and the activity row qᵀA live in different spaces.
No support minimality, feasibility or dynamical stability is implicit in a row.
-/

namespace CRNT.ActivityRows

open CRNT.RatioClosure

variable {S J : Type} [Fintype S] [Fintype J]
  {A : (J → ℝ) → S → ℝ} {q : S → ℝ} {c : J → ℝ}

/-- A species charge realizing a specified row on activity space. -/
def Row (A : (J → ℝ) → S → ℝ) (q : S → ℝ) (c : J → ℝ) : Prop :=
  ∀ v, ∑ s, q s * A v s = ∑ j, c j * v j

theorem Row.balance (h : Row A q c) {v : J → ℝ} (hv : A v = 0) :
    ∑ j, c j * v j = 0 := by rw [← h, hv]; simp

/-- A linear invariant of the whole kernel is exactly a species charge.
This applies to the original matrix. Rows discovered after merging need not
lift to the same off-equilibrium identities. -/
theorem exists_row_iff (M : S → J → ℝ) (c : J → ℝ) :
    (∃ q, Row (fun v s => ∑ j, M s j * v j) q c) ↔
    ∀ v : J → ℝ, (∀ s, ∑ j, M s j * v j = 0) → ∑ j, c j * v j = 0 := by
  constructor
  · rintro ⟨q, h⟩ v hv
    exact h.balance (funext hv)
  intro h
  have hc : c ∈ Submodule.span ℝ (Set.range M) := by
    rw [← orthSum_orthSum (Submodule.span ℝ (Set.range M)), mem_orthSum]
    intro v hv
    apply h v
    intro s
    simpa only [mul_comm] using
      mem_orthSum.mp hv (M s) (Submodule.subset_span ⟨s, rfl⟩)
  obtain ⟨q, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hc
  refine ⟨q, fun v => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- A nonzero nonnegative row excludes every strictly positive activity vector.
Apply to either orientation of a one-signed support. -/
theorem Row.obstruction (h : Row A q c) (hc : ∀ j, 0 ≤ c j) (hp : ∃ j, 0 < c j)
    {v : J → ℝ} (hv : ∀ j, 0 < v j) : A v ≠ 0 := by
  intro ha
  obtain ⟨j,hj⟩ := hp
  exact (Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (hv i).le)
    ⟨j, Finset.mem_univ _, mul_pos hj (hv j)⟩).ne' (h.balance ha)

/-- Signed change to one column, e.g. the rate-weighted reaction vector for
an added channel or its negative for removal. The activity alphabet is fixed. -/
def edit (A : (J → ℝ) → S → ℝ) (j : J) (d : S → ℝ) (v : J → ℝ) (s : S) :=
  A v s + d s * v j

theorem Row.edit_iff (h : Row A q c) (j : J) (d : S → ℝ) :
    Row (edit A j d) q c ↔ ∑ s, q s * d s = 0 := by
  have delta (v : J → ℝ) : ∑ s, q s * edit A j d v s =
      (∑ i, c i * v i) + (∑ s, q s * d s) * v j := by
    simp only [edit, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, h v]
  constructor
  · intro he
    have e := he (fun _ => 1)
    rw [delta, mul_one] at e
    exact add_left_cancel (e.trans (add_zero _).symm)
  · intro hd v
    rw [delta, hd, zero_mul, add_zero]

variable [DecidableEq J]

/-- Inverse edit for a specified charge. A single column can change exactly
its own coefficient by the charge increment. -/
theorem Row.edit_row (h : Row A q c) (j : J) (d : S → ℝ) :
    Row (edit A j d) q (c + Pi.single j (∑ s, q s * d s)) := by
  intro v
  simp [edit, Pi.single_apply, mul_add, add_mul, Finset.sum_add_distrib,
    ← mul_assoc, ← Finset.sum_mul, h v]

/-- For a fixed nonzero charge and unrestricted real matrix edits, the minimum
set of changed columns is exactly the support of the row difference. This does
not assert that a particular reaction catalogue realizes these changes. -/
theorem Row.minimal_columns [DecidableEq S] (h : Row A q c)
    (s : S) (hs : q s ≠ 0) (target : J → ℝ) :
    ∃ A' : (J → ℝ) → S → ℝ, Row A' q target ∧
      (∀ j, A' (Pi.single j 1) = A (Pi.single j 1) ↔ target j = c j) ∧
      ∀ B, Row B q target → ∀ j, B (Pi.single j 1) = A (Pi.single j 1) →
        A' (Pi.single j 1) = A (Pi.single j 1) := by
  let delta (v : J → ℝ) := (∑ j, (target j - c j) * v j) / q s
  let A' (v : J → ℝ) := A v + Pi.single s (delta v)
  have ht : Row A' q target := by
    intro v
    simp [A', Pi.single_apply, mul_add, Finset.sum_add_distrib, h v]
    unfold delta
    rw [mul_div_cancel₀ _ hs]
    simp [sub_mul, Finset.sum_sub_distrib]
  have necessary (B) (hb : Row B q target) (j : J)
      (hj : B (Pi.single j 1) = A (Pi.single j 1)) : target j = c j := by
    have he := hb (Pi.single j 1)
    rw [hj, h] at he
    simpa [Pi.single_apply] using he.symm
  have same (j : J) (hj : target j = c j) : A' (Pi.single j 1) = A (Pi.single j 1) := by
    have hz : delta (Pi.single j 1) = 0 := by simp [delta, Pi.single_apply, hj]
    simp [A', hz]
  exact ⟨A', ht, fun j => ⟨necessary _ ht j, same j⟩,
    fun B hb j hj => same j (necessary B hb j hj)⟩

/-- A binomial with a nonzero leading coefficient requires a positive ratio.
Any shared nonzero regulator cancels, including a state-dependent inhibitor. -/
theorem Row.regulated_ratio {i j : J} {a b g m n : ℝ} {v : J → ℝ}
    (h : Row A q (Pi.single i a - Pi.single j b)) (hz : A v = 0)
    (ha : a ≠ 0) (hg : g ≠ 0) (hm : 0 < m) (hn : 0 < n)
    (hi : v i = g * m) (hj : v j = g * n) :
    m / n = b / a ∧ 0 < b / a := by
  have he := h.balance hz
  simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib, hi, hj] at he
  have hr : m / n = b / a := by
    rw [div_eq_div_iff hn.ne' ha]
    apply mul_left_cancel₀ hg
    linarith
  exact ⟨hr, hr ▸ div_pos hm hn⟩

/-- A binomial row with common factor g(t) and a unit output gap integrates
the weighted output error along a differentiable trajectory. -/
theorem Row.integrator {i j : J} {a b g out t : ℝ} {v : J → ℝ}
    (h : Row A q (Pi.single i a - Pi.single j b)) (hb : b ≠ 0)
    (hi : v i = g) (hj : v j = g * out)
    {x : ℝ → Concentration S} (hd : ∀ s, HasDerivAt (fun τ => x τ s) (A v s) t) :
    HasDerivAt (fun τ => Network.concentrationCharge q (x τ))
      (-b * g * (out - a / b)) t := by
  have he : ∑ s, q s * A v s = -b * g * (out - a / b) := by
    rw [h v]
    simp [Pi.single_apply, sub_mul, Finset.sum_sub_distrib, hi, hj]
    field_simp
    ring
  rw [← he]
  exact HasDerivAt.fun_sum fun s _ => (hd s).const_mul (q s)

/-- A separate stability criterion. When the charge error is the output error
(up to a constant offset) and the effective gain has a positive lower bound b, its
squared error decays exponentially. This does not control other modes. -/
theorem squared_error_bound (e gain : ℝ → ℝ) {b : ℝ}
    (hg : ∀ t, 0 ≤ t → b ≤ gain t)
    (hd : ∀ t, 0 ≤ t → HasDerivAt e (-gain t * e t) t) {t : ℝ} (ht : 0 ≤ t) :
    e t ^ 2 ≤ e 0 ^ 2 * Real.exp (-(2 * b * t)) := by
  let f (s : ℝ) := e s ^ 2 * Real.exp (2 * b * s)
  have derivs (s : ℝ) (hs : 0 ≤ s) :
      HasDerivAt f (2 * (b - gain s) * e s ^ 2 * Real.exp (2 * b * s)) s := by
    have he : HasDerivAt (fun z => Real.exp (2 * b * z))
        (Real.exp (2 * b * s) * (2 * b)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * b)).exp
    convert ((hd s hs).pow 2).mul he using 1
    simp
    ring
  have anti : AntitoneOn f (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s hs => (derivs s hs).continuousAt.continuousWithinAt
    · exact fun s hs => (derivs s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' : 0 ≤ s := interior_subset hs
      rw [(derivs s hs').deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr (hg s hs')))
        (sq_nonneg _)) (Real.exp_pos _).le
  have he := anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  simpa [f] using he

/-- An output-aligned row gives a trajectory bound when its effective gain
stays above a positive floor. No uniform floor is inferred from positivity. -/
theorem Row.output_bound {i j : J} {a b : ℝ}
    (h : Row A q (Pi.single i a - Pi.single j b)) (hb : b ≠ 0)
    (x : ℝ → Concentration S) (v : ℝ → J → ℝ) (out : ℝ → ℝ)
    (hd : ∀ t, 0 ≤ t → ∀ s, HasDerivAt (fun τ => x τ s) (A (v t) s) t)
    (hj : ∀ t, 0 ≤ t → v t j = v t i * out t)
    (offset : ℝ) (halign : ∀ t, out t = Network.concentrationCharge q (x t) + offset)
    {floor : ℝ} (hg : ∀ t, 0 ≤ t → floor ≤ b * v t i) {t : ℝ} (ht : 0 ≤ t) :
    (out t - a / b)^2 ≤ (out 0 - a / b)^2 * Real.exp (-(2 * floor * t)) := by
  refine squared_error_bound (fun z => out z - a / b) (fun z => b * v z i) hg ?_ ht
  intro z hz
  have hder := h.integrator hb (v := v z) rfl (hj z hz) (hd z hz)
  have he : (fun τ => out τ - a / b) =
      (fun τ => Network.concentrationCharge q (x τ) + offset - a / b) := by
    funext τ
    rw [halign]
  rw [he, ← neg_mul]
  exact (hder.add_const offset).sub_const _

section Regulated

variable {E : Type} [Fintype E] (y : J → Complex S) (z : J → Complex E)
  (g : Concentration S → E → ℝ)

/-- Independent kinetic labels for reactions with the same reactant but different
modifiers. The functions g can depend on the entire state. -/
def regulated (x : Concentration S) (j : J) : ℝ :=
  (y j).massActionMonomial x * (z j).massActionMonomial (g x)

omit [DecidableEq J] [Fintype J] in
theorem regulated_lift (x : Concentration S) (j : J) :
    regulated y z g x j =
      Complex.massActionMonomial (Sum.elim (y j) (z j)) (Sum.elim x (g x)) := by
  simp [regulated, Complex.massActionMonomial, Fintype.prod_sum_type]

omit [DecidableEq J] [Fintype J] in
/-- Only a pure species direction in the augmented span certifies ACR. Uncancelled
regulator coordinates cannot be dropped. K is scaled by the reference activities. -/
theorem regulated_pin [DecidableEq S] [DecidableEq E] (A : (J → ℝ) → S → ℝ)
    {x₀ x : Concentration S} (h₀ : x₀.Positive) (hx : x.Positive)
    (hg₀ : Concentration.Positive (g x₀)) (hg : Concentration.Positive (g x))
    (hs : A (regulated y z g x) = 0) {n : ℕ} {s : S}
    (h : Pi.single (Sum.inl s) (1 : ℝ) ∈
      stage (fun j => Sum.elim (y j) (z j))
        {v | A (fun j => regulated y z g x₀ j * v j) = 0} n) :
    x s = x₀ s := by
  have p₀ : Concentration.Positive (Sum.elim x₀ (g x₀)) := by
    rintro (i | i)
    exact h₀ i
    exact hg₀ i
  have p : Concentration.Positive (Sum.elim x (g x)) := by
    rintro (i | i)
    exact hx i
    exact hg i
  have he : (fun j => regulated y z g x₀ j *
      activity (fun k => Sum.elim (y k) (z k)) (Sum.elim x₀ (g x₀)) (Sum.elim x (g x)) j)
      = regulated y z g x := by
    funext j
    rw [regulated_lift, regulated_lift, activity,
      mul_div_cancel₀ _ (Complex.massActionMonomial_pos p₀ _).ne']
  have hz := mem_orthSum.mp (sound (fun j => Sum.elim (y j) (z j))
    {v | A (fun j => regulated y z g x₀ j * v j) = 0} p₀ p
    (by change A _ = 0; rw [he, hs]) n) _ h
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (hx s)) (Set.mem_Ioi.mpr (h₀ s))
  simpa [Pi.single_apply, sub_eq_zero] using hz

end Regulated

end CRNT.ActivityRows
