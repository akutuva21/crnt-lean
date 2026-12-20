import CRNT.Design.AffineRatioClosure

/-!
# Positive factors as seeds for affine ratio closure

A polynomial combination of balances can vanish only through its binomial
factor if the cofactor is strictly positive. The combination and cofactor may
depend on the concentrations. The rule also works with previously proved
equations, so cancellation and linear closure can alternate.
-/

namespace CRNT.RatioClosure.Affine

variable {S J : Type} [Fintype S]

theorem cancel_positive {p a b c : ℝ} (hp : 0 < p) (h : p * (a - c * b) = 0) :
    a = c * b :=
  sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hp.ne')

/-- A certificate directly against the original vector field. -/
theorem cancel_balance [DecidableEq S] {N : Network S} {κ : N.RateConstants}
    {x : Concentration S} (hs : N.IsMassActionSteadyState κ x)
    (q : S → ℝ) {p a b c : ℝ} (hp : 0 < p)
    (h : p * (a - c * b) = ∑ s, q s * N.massActionVectorField κ x s) :
    a = c * b := by
  apply cancel_positive hp
  rw [h]
  exact Finset.sum_eq_zero fun s _ => by rw [hs s, mul_zero]

variable {y : J → Complex S} {K : Set (J → ℝ)} {W : Submodule ℝ (Option S → ℝ)}

/-- Sound starting spaces need no supplied steady state. -/
def Valid (y : J → Complex S) (K : Set (J → ℝ)) (W : Submodule ℝ (Option S → ℝ)) :=
  ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ∈ orthSum W

theorem valid_stage (n : ℕ) : Valid y K (stage y K n) :=
  fun _ hx hk => sound y K hx hk n

theorem Valid.advance (hw : Valid y K W) : Valid y K (step y K W) := by
  intro x hx hk
  have ih := hw x hx hk
  rw [step, mem_orthSum]
  intro d hd
  obtain ⟨u, hu, w, hw', rfl⟩ := Submodule.mem_sup.mp hd
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mem_orthSum.mp ih u hu, zero_add]
  refine mem_orthSum.mp (mem_orthSum_span ?_) w hw'
  rintro _ ⟨i,j,b,rfl,h⟩
  exact (equation_iff y hx i j b).mpr (h _ hk (respects y hx ih))

/-- Neither side of the binomial needs to occur as a reaction source. -/
theorem Valid.factor (hw : Valid y K W) (a b : Complex S) {c : ℝ} (hc : 0 < c)
    (p : Concentration S → ℝ) (hp : ∀ x : Concentration S, x.Positive → 0 < p x)
    (h : ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ∈ orthSum W →
      p x * (a.massActionMonomial x - c * b.massActionMonomial x) = 0) :
    Valid y K (W ⊔ Submodule.span ℝ {equation (a.toRealVector - b.toRealVector) (Real.log c)}) := by
  intro x hx hk
  have ih := hw x hx hk
  rw [mem_orthSum]
  intro d hd
  obtain ⟨u, hu, w, hw', rfl⟩ := Submodule.mem_sup.mp hd
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, mem_orthSum.mp ih u hu, zero_add]
  refine mem_orthSum.mp (mem_orthSum_span ?_) w hw'
  rintro _ (rfl : _ = equation _ _)
  have he := equation_iff (![a,b] : Fin 2 → Complex S) hx 0 1 (Real.log c)
  rw [Real.exp_log hc] at he
  exact he.mpr (cancel_positive (hp x hx) (h x hx hk ih))

theorem Valid.complete [DecidableEq S] (hw : Valid y K W)
    (hr : ∀ v, Respects y W v → v ∈ K) (hc : Pi.single none (1 : ℝ) ∉ W)
    (d : Option S → ℝ) :
    d ∈ W ↔ ∀ x : Concentration S, x.Positive → monomials y x ∈ K → point x ⬝ᵥ d = 0 := by
  obtain ⟨_,_,hz⟩ := consistent_iff.mp hc
  exact ⟨fun hd x hx hk => mem_orthSum.mp (hw x hx hk) _ hd,
    fun h => complete_slice hz d (fun z hz' h' => h z hz' (hr _ (respects y hz' h')))⟩

end CRNT.RatioClosure.Affine
