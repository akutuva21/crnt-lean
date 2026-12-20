import CRNT.Design.RatioClosure

/-!
# Reference-free closure of monomial ratios

Keep the affine constant in a homogeneous coordinate. An equation (d,b) represents
d · log x = b. The unknown activities are unscaled. At zero residual, consistency
and every real log-linear invariant are decided by subspace membership.
-/

namespace CRNT.RatioClosure.Affine

noncomputable section

variable {J S : Type} (y : J → Complex S) (K : Set (J → ℝ))

/-- The constant coordinate is at none, with the sign moved to the left. -/
def equation (d : S → ℝ) (b : ℝ) : Option S → ℝ
  | none => -b
  | some s => d s

/-- Weighted equalities required of the unscaled activities. -/
def Respects (W : Submodule ℝ (Option S → ℝ)) (v : J → ℝ) : Prop :=
  ∀ i j b, equation (gap y i j) b ∈ W → v i = Real.exp b * v j

/-- Extract all positive proportionalities of coordinate functionals on the
restricted kernel. Contradictory constants are retained in the span. -/
def step (W : Submodule ℝ (Option S → ℝ)) : Submodule ℝ (Option S → ℝ) :=
  W ⊔ Submodule.span ℝ {e | ∃ i j b, e = equation (gap y i j) b ∧
    ∀ v ∈ K, Respects y W v → v i = Real.exp b * v j}

def stage : ℕ → Submodule ℝ (Option S → ℝ)
  | 0 => ⊥
  | n + 1 => step y K (stage n)

theorem infer {W : Submodule ℝ (Option S → ℝ)} {i j : J} {b : ℝ}
    (h : ∀ v ∈ K, Respects y W v → v i = Real.exp b * v j) :
    equation (gap y i j) b ∈ step y K W :=
  (show Submodule.span ℝ _ ≤ step y K W from le_sup_right)
    (Submodule.subset_span ⟨i, j, b, rfl, h⟩)

variable [Fintype S]

/-- The extra dimension can record an inconsistent equation. -/
theorem stabilized :
    step y K (stage y K (Fintype.card S + 1)) = stage y K (Fintype.card S + 1) := by
  have aux (n : ℕ) : step y K (stage y K n) = stage y K n ∨
      n ≤ Module.finrank ℝ (stage y K n) := by
    induction n with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ n ih =>
      by_cases he : step y K (stage y K n) = stage y K n
      · left
        rw [stage, he, he]
      exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt (ih.resolve_left he)
        (Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_left (Ne.symm he)))))
  rcases aux (Fintype.card S + 1) with h | h
  · exact h
  symm
  apply Submodule.eq_of_le_of_finrank_le le_sup_left
  exact (Submodule.finrank_le _).trans (by rwa [Module.finrank_pi, Fintype.card_option])

def point (x : Concentration S) : Option S → ℝ
  | none => 1
  | some s => Real.log (x s)

def monomials (x : Concentration S) (i : J) := (y i).massActionMonomial x

variable {x : Concentration S}

theorem equation_iff (hx : x.Positive) (i j : J) (b : ℝ) :
    point x ⬝ᵥ equation (gap y i j) b = 0 ↔
    monomials y x i = Real.exp b * monomials y x j := by
  have hi := Complex.massActionMonomial_pos hx (y i)
  have hj := Complex.massActionMonomial_pos hx (y j)
  unfold monomials
  rw [← Real.log_injOn_pos.eq_iff (Set.mem_Ioi.mpr hi)
    (Set.mem_Ioi.mpr (mul_pos (Real.exp_pos b) hj)),
    Real.log_mul (Real.exp_pos b).ne' hj.ne', Real.log_exp,
    log_massActionMonomial hx, log_massActionMonomial hx, dotProduct, Fintype.sum_option]
  simp only [point, equation, one_mul, gap, Pi.sub_apply, Complex.toRealVector_apply,
    mul_sub, Finset.sum_sub_distrib]
  simp only [mul_comm]
  constructor <;> intro h <;> linarith

theorem respects {W : Submodule ℝ (Option S → ℝ)}
    (hx : x.Positive) (hw : point x ∈ orthSum W) : Respects y W (monomials y x) :=
  fun i j b he => (equation_iff y hx i j b).mp (mem_orthSum.mp hw _ he)

/-- Every positive solution satisfies all inferred affine equations. -/
theorem sound (hx : x.Positive) (hk : monomials y x ∈ K) (n : ℕ) :
    point x ∈ orthSum (stage y K n) := by
  induction n with
  | zero => simp [stage, mem_orthSum]
  | succ n ih =>
    rw [stage, step, mem_orthSum]
    intro d hd
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hd
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mem_orthSum.mp ih u hu, zero_add]
    refine mem_orthSum.mp (mem_orthSum_span ?_) w hw
    rintro _ ⟨i,j,b,rfl,h⟩
    exact (equation_iff y hx i j b).mpr (h _ hk (respects y hx ih))

variable {W : Submodule ℝ (Option S → ℝ)}

/-- A homogeneous vector with nonzero constant coordinate can be rescaled to
the log of a positive point. -/
theorem realize {u : Option S → ℝ} (hu : u ∈ orthSum W) (hn : u none ≠ 0) :
    ∃ x : Concentration S, x.Positive ∧ point x ∈ orthSum W ∧
      point x = (u none)⁻¹ • u := by
  let x : Concentration S := fun s => Real.exp ((u none)⁻¹ * u (some s))
  have he : point x = (u none)⁻¹ • u := by
    funext i
    cases i <;> simp [point, x, hn]
  exact ⟨x, fun _ => Real.exp_pos _, he.symm ▸ (orthSum W).smul_mem _ hu, he⟩

/-- A consistent affine slice determines its entire homogeneous annihilator. -/
theorem complete_slice (hx : point x ∈ orthSum W) (d : Option S → ℝ)
    (h : ∀ z : Concentration S, z.Positive → point z ∈ orthSum W → point z ⬝ᵥ d = 0) :
    d ∈ W := by
  have aux (u : Option S → ℝ) (hu : u ∈ orthSum W) (hn : u none ≠ 0) : u ⬝ᵥ d = 0 := by
    obtain ⟨z,hz,hz',he⟩ := realize hu hn
    have e := h z hz hz'
    rw [he, smul_dotProduct, smul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_left (inv_ne_zero hn)
  rw [← orthSum_orthSum W, mem_orthSum]
  intro u hu
  change d ⬝ᵥ u = 0
  rw [dotProduct_comm]
  by_cases hn : u none = 0
  · have hsum := aux (u + point x) ((orthSum W).add_mem hu hx) (by simp [hn, point])
    rwa [add_dotProduct, aux _ hx (by simp [point]), add_zero] at hsum
  exact aux u hu hn

/-- The span of the homogeneous log points of all positive solutions. -/
def logSpan : Submodule ℝ (Option S → ℝ) :=
  Submodule.span ℝ {u | ∃ x : Concentration S, x.Positive ∧ monomials y x ∈ K ∧ u = point x}

/-- Exact characterization even with nonzero residual. Closure is complete for
real affine log invariants precisely when the log points span the predicted slice
in homogeneous coordinates. This is a semantic criterion, not a feasibility test. -/
theorem complete_iff (n : ℕ) :
    (∀ d, d ∈ stage y K n ↔
      ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ⬝ᵥ d = 0) ↔
    logSpan y K = orthSum (stage y K n) := by
  have he (d : Option S → ℝ) : d ∈ orthSum (logSpan y K) ↔
      ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ⬝ᵥ d = 0 := by
    constructor
    · intro hd x hx hk
      rw [dotProduct_comm]
      exact mem_orthSum.mp hd _ (Submodule.subset_span ⟨x,hx,hk,rfl⟩)
    · intro h
      apply mem_orthSum_span
      rintro _ ⟨x,hx,hk,rfl⟩
      exact (dotProduct_comm d _).trans (h x hx hk)
  constructor
  · intro h
    have eq : stage y K n = orthSum (logSpan y K) :=
      Submodule.ext fun d => (h d).trans (he d).symm
    rw [eq, orthSum_orthSum]
  · intro h d
    rw [← he, h, orthSum_orthSum]

/-- A spanning family of actual solutions suffices even if linear activity
constraints remain. No density or smoothness assumption is needed. -/
theorem complete_of_witnesses {I : Type} (n : ℕ) (z : I → Concentration S)
    (hp : ∀ i, (z i).Positive) (hk : ∀ i, monomials y (z i) ∈ K)
    (hw : orthSum (stage y K n) ≤ Submodule.span ℝ (Set.range fun i => point (z i))) :
    ∀ d, d ∈ stage y K n ↔
      ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ⬝ᵥ d = 0 := by
  apply (complete_iff y K n).mpr
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,hkx,rfl⟩
    exact sound y K hx hkx n
  · apply hw.trans
    apply Submodule.span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨z i, hp i, hk i, rfl⟩

/-- Lift a linear equation on log displacements to an affine equation through x. -/
def through (x : Concentration S) : (S → ℝ) →ₗ[ℝ] (Option S → ℝ) where
  toFun d := equation d ((fun s => Real.log (x s)) ⬝ᵥ d)
  map_add' d e := by
    funext i
    cases i <;> simp [equation, dotProduct_add, add_comm]
  map_smul' r d := by
    funext i
    cases i <;> simp [equation, dotProduct_smul]

theorem through_apply (d : S → ℝ) (s : S) : through x d (some s) = d s := rfl

theorem through_iff (d : S → ℝ) (b : ℝ) :
    through x d = equation d b ↔ point x ⬝ᵥ equation d b = 0 := by
  rw [dotProduct, Fintype.sum_option]
  simp only [point, equation, one_mul]
  constructor
  · intro h
    have he := congrFun h none
    simp [through, equation, dotProduct] at he
    linarith
  · intro h
    funext i
    cases i
    · simp [through, equation, dotProduct]
      linarith
    · rfl

theorem scaled_respects (hx : x.Positive) (U : Submodule ℝ (S → ℝ)) (v : J → ℝ) :
    Respects y (U.map (through x)) (fun i => monomials y x i * v i) ↔
      RatioClosure.Respects y U v := by
  have hp (i : J) : 0 < monomials y x i := Complex.massActionMonomial_pos hx _
  constructor
  · intro h i j hg
    let b := (fun s => Real.log (x s)) ⬝ᵥ gap y i j
    have he : through x (gap y i j) = equation (gap y i j) b := rfl
    have hratio := (equation_iff y hx i j b).mp ((through_iff _ _).mp he)
    have hv := h i j b ⟨_,hg,he⟩
    rw [← mul_assoc, ← hratio] at hv
    exact mul_left_cancel₀ (hp i).ne' hv
  · rintro h i j b ⟨d,hd,he⟩
    have heq : d = gap y i j := funext fun s => congrFun he (some s)
    subst d
    simp only [h i j hd, (equation_iff y hx i j b).mp ((through_iff _ _).mp he), mul_assoc]

/-- Round-by-round equivalence to the original normalized algorithm, for *any*
positive reference solution. This requires neither zero residual nor toricity. -/
theorem stage_eq_map (hx : x.Positive) (hk : monomials y x ∈ K) (n : ℕ) :
    stage y K n =
      (RatioClosure.stage y {v | (fun i => monomials y x i * v i) ∈ K} n).map
        (through x) := by
  let scaled : Set (J → ℝ) := {v | (fun i => monomials y x i * v i) ∈ K}
  have hp (i : J) : 0 < monomials y x i := Complex.massActionMonomial_pos hx _
  induction n with
  | zero => rw [stage, RatioClosure.stage, Submodule.map_bot]
  | succ n ih =>
    let U := RatioClosure.stage y scaled n
    have hr : Respects y (U.map (through x)) (monomials y x) := by
      rw [← show stage y K n = U.map (through x) from ih]
      exact respects y hx (sound y K hx hk n)
    rw [stage, RatioClosure.stage, step, RatioClosure.step, ih,
      Submodule.map_sup, Submodule.map_span]
    congr 2
    ext e
    constructor
    · rintro ⟨i,j,b,rfl,h⟩
      have hc := h _ hk hr
      refine ⟨gap y i j, ⟨i,j,rfl,?_⟩,
        (through_iff _ _).mpr ((equation_iff y hx i j b).mpr hc)⟩
      intro v hv hv'
      have he := h _ hv ((scaled_respects y hx U v).mpr hv')
      rw [← mul_assoc, ← hc] at he
      exact mul_left_cancel₀ (hp i).ne' he
    · rintro ⟨_,⟨i,j,rfl,h⟩,rfl⟩
      let b := (fun s => Real.log (x s)) ⬝ᵥ gap y i j
      have he : through x (gap y i j) = equation (gap y i j) b := rfl
      have hc := (equation_iff y hx i j b).mp ((through_iff _ _).mp he)
      refine ⟨i,j,b,he,?_⟩
      intro w hw hw'
      let v := fun i => w i / monomials y x i
      have hv : (fun i => monomials y x i * v i) = w :=
        funext fun i => mul_div_cancel₀ _ (hp i).ne'
      have hvk : v ∈ scaled := by
        change (fun i => monomials y x i * v i) ∈ K
        rwa [hv]
      have hv' := (scaled_respects y hx U v).mp (by rw [hv]; exact hw')
      rw [← hv]
      simp only [h v hvk hv', hc, mul_assoc]

/-- The exponent space computed with a positive reference is the projection of
the reference-free space. Hence the choice of reference cannot affect it. -/
theorem projected_iff (hx : x.Positive) (hk : monomials y x ∈ K) (n : ℕ) (d : S → ℝ) :
    d ∈ RatioClosure.stage y {v | (fun i => monomials y x i * v i) ∈ K} n ↔
      ∃ b, equation d b ∈ stage y K n := by
  rw [stage_eq_map y K hx hk]
  constructor
  · intro hd
    exact ⟨(fun s => Real.log (x s)) ⬝ᵥ d, d, hd, rfl⟩
  · rintro ⟨_, e, he, heq⟩
    have hed : e = d := funext fun s => congrFun heq (some s)
    exact hed ▸ he

variable [DecidableEq S]

/-- The pure constant equation 1 = 0 is the only obstruction to a positive
solution of the log equations. -/
theorem consistent_iff :
    Pi.single none (1 : ℝ) ∉ W ↔
    ∃ x : Concentration S, x.Positive ∧ point x ∈ orthSum W := by
  constructor
  · intro h
    by_contra he
    apply h
    rw [← orthSum_orthSum W, mem_orthSum]
    intro u hu
    change Pi.single none (1 : ℝ) ⬝ᵥ u = 0
    rw [single_dotProduct, one_mul]
    by_contra hn
    obtain ⟨z,hz,hz',_⟩ := realize hu hn
    exact he ⟨z,hz,hz'⟩
  · rintro ⟨x,_,hx⟩ h
    have hz : point x ⬝ᵥ Pi.single none 1 = 0 := mem_orthSum.mp hx _ h
    simp [point, dotProduct_single] at hz

/-- If the weighted merges annihilate the residual matrix, testing consistency
decides positive feasibility, without a known steady state. -/
theorem feasible_iff {n : ℕ} (hr : ∀ v, Respects y (stage y K n) v → v ∈ K) :
    (∃ x : Concentration S, x.Positive ∧ monomials y x ∈ K) ↔
      Pi.single none (1 : ℝ) ∉ stage y K n := by
  rw [consistent_iff]
  exact ⟨fun ⟨x,hx,h⟩ => ⟨x,hx,sound y K hx h n⟩,
    fun ⟨x,hx,h⟩ => ⟨x,hx,hr _ (respects y hx h)⟩⟩

/-- At zero residual and with consistent equations, the span contains *every*
affine log invariant, including those whose exponents were never columns. -/
theorem complete {n : ℕ} (hr : ∀ v, Respects y (stage y K n) v → v ∈ K)
    (hc : Pi.single none (1 : ℝ) ∉ stage y K n) (d : Option S → ℝ) :
    d ∈ stage y K n ↔
    ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ⬝ᵥ d = 0 := by
  obtain ⟨_,_,hw⟩ := consistent_iff.mp hc
  exact ⟨fun hd x hx hk => mem_orthSum.mp (sound y K hx hk n) _ hd,
    fun h => complete_slice hw d (fun z hz h' => h z hz (hr _ (respects y hz h')))⟩

/-- Test an arbitrary ratio of monomials, even outside the activity list. -/
theorem ratio_iff {n : ℕ} (hr : ∀ v, Respects y (stage y K n) v → v ∈ K)
    (hc : Pi.single none (1 : ℝ) ∉ stage y K n)
    (a b : Complex S) {c : ℝ} (hp : 0 < c) :
    equation (a.toRealVector - b.toRealVector) (Real.log c) ∈ stage y K n ↔
    ∀ x : Concentration S, x.Positive → monomials y x ∈ K →
      a.massActionMonomial x = c * b.massActionMonomial x := by
  rw [complete y K hr hc]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  apply forall_congr'
  intro _
  have h := equation_iff (![a,b] : Fin 2 → Complex S) hx 0 1 (Real.log c)
  rw [Real.exp_log hp] at h
  exact h

variable (N : Network S) (κ : N.RateConstants)

/-- The original, unscaled kernel. No concentration parameter is needed. -/
def rawKernel : Set (N.ComplexIdx → ℝ) :=
  {v | N.complexMap (N.kineticMap κ v) = 0}

theorem steady_iff (x : Concentration S) :
    N.IsMassActionSteadyState κ x ↔
    monomials (fun i : N.ComplexIdx => i.val) x ∈ rawKernel N κ := by
  change _ ↔ N.complexMap (N.kineticMap κ (N.complexMonomialVector x)) = 0
  rw [← N.massActionVectorField_eq]
  exact ⟨fun h => funext h, fun h s => congrFun h s⟩

/-- A polynomial two-copy test for a specified ratio. Feasibility is explicit
on both sides, so an empty positive locus never counts as robustness. -/
theorem pinned_iff_no_counterexample (a b : Complex S) :
    ((∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : Concentration S, x.Positive → N.IsMassActionSteadyState κ x →
        a.massActionMonomial x = c * b.massActionMonomial x) ↔
    ((∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x) ∧
      ¬ ∃ x z : Concentration S,
        x.Positive ∧ N.IsMassActionSteadyState κ x ∧
        z.Positive ∧ N.IsMassActionSteadyState κ z ∧
        a.massActionMonomial x * b.massActionMonomial z ≠
        a.massActionMonomial z * b.massActionMonomial x) := by
  constructor
  · rintro ⟨hne, c, _, h⟩
    refine ⟨hne, ?_⟩
    rintro ⟨x,z,hx,hxs,hz,hzs,hne'⟩
    apply hne'
    rw [h x hx hxs, h z hz hzs]
    ring
  · rintro ⟨⟨z,hz,hzs⟩,h⟩
    have hb := Complex.massActionMonomial_pos hz b
    refine ⟨⟨z,hz,hzs⟩, a.massActionMonomial z / b.massActionMonomial z,
      div_pos (Complex.massActionMonomial_pos hz a) hb, ?_⟩
    intro x hx hxs
    rw [div_mul_eq_mul_div, eq_div_iff hb.ne']
    exact Classical.byContradiction fun hn => h ⟨x,z,hx,hxs,hz,hzs,hn⟩

/-- Non-vacuous fixed-rate ACR via affine span membership. -/
theorem acr_iff (n : ℕ)
    (hr : ∀ v, Respects (fun i : N.ComplexIdx => i.val)
      (stage (fun i => i.val) (rawKernel N κ) n) v → v ∈ rawKernel N κ)
    (hc : Pi.single none (1 : ℝ) ∉ stage (fun i => i.val) (rawKernel N κ) n) (s : S) :
    N.HasACRAt κ s ↔ ∃ b, equation (Pi.single s 1) b ∈
      stage (fun i => i.val) (rawKernel N κ) n := by
  have eq (x : Concentration S) (b : ℝ) :
      point x ⬝ᵥ equation (Pi.single s 1) b = 0 ↔ Real.log (x s) = b := by
    rw [dotProduct, Fintype.sum_option]
    simp [point, equation, Pi.single_apply]
    constructor <;> intro h <;> linarith
  constructor
  · rintro ⟨c,hc'⟩
    refine ⟨Real.log c, (complete _ _ hr hc _).mpr ?_⟩
    intro x hx hk
    rw [eq, hc' x hx ((steady_iff N κ x).mpr hk)]
  · rintro ⟨b,hb⟩
    refine ⟨Real.exp b, fun x hx h => ?_⟩
    have hv := (complete _ _ hr hc _).mp hb x hx ((steady_iff N κ x).mp h)
    rw [← (eq x b).mp hv, Real.exp_log (hx s)]

end
end CRNT.RatioClosure.Affine
