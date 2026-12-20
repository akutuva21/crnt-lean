import CRNT.Design.RealTransfer

/-!
# Finite certificates despite a line of boundary equilibria

This is the network in test/ratio_closure/squares.json. The first field is
x ((x - 1)² + (y - 1)²) and the second is zero. Every monomial ratio has a
certificate at these rates. The original polynomial zero set is infinite.
-/

namespace CRNT.Examples.RealRatioSquares
open MvPolynomial CRNT.RatioClosure.RealCertificate
noncomputable section

def src : Fin 5 → Complex (Fin 2) := ![![1, 0], ![2, 0], ![3, 0], ![1, 1], ![1, 2]]
def dst : Fin 5 → Complex (Fin 2) := ![![2, 0], ![1, 0], ![4, 0], ![0, 1], ![2, 2]]
def N : Network (Fin 2) := ⟨Fin 5, inferInstance, inferInstance,
  fun r => ⟨src r, dst r⟩⟩
def rates : N.RateConstants :=
  ⟨(![2, 2, 1, 2, 1] : Fin 5 → ℝ), by
    intro r
    change Fin 5 at r
    fin_cases r <;> norm_num⟩

theorem polynomial (s : Fin 2) : N.steadyStatePolynomial rates s =
    if s = 0 then X 0 * ((X 0 - 1)^2 + (X 1 - 1)^2) else 0 := by
  apply MvPolynomial.funext
  intro x
  rw [Network.eval_steadyStatePolynomial]
  change (∑ i : Fin 5, (![2,2,1,2,1] : Fin 5 → ℝ) i * (src i).massActionMonomial x *
    ((dst i s : ℝ) - (src i s : ℝ))) = _
  fin_cases s <;> norm_num [Fin.sum_univ_succ, src, dst,
    Complex.massActionMonomial, Fin.prod_univ_succ]
  ring

theorem boundary (y : ℝ) : N.IsMassActionSteadyState rates ![0,y] := by
  intro s
  rw [← Network.eval_steadyStatePolynomial, polynomial]
  split <;> simp

theorem algebraic : PositiveAlgebraic (N.steadyStatePolynomial rates) := by
  intro B _ _ _ hr f hf hu i
  obtain ⟨u,hu⟩ := hu 0
  have hn : f (X 0) ≠ 0 := fun he => by simp [he] at hu
  have h := hf 0
  rw [polynomial, ite_eq_left rfl, map_mul, map_add, map_pow, map_pow, map_sub, map_sub,
    map_one] at h
  have hs := (mul_eq_zero.mp h).resolve_left hn
  have he : f (X i) = 1 := by
    fin_cases i
    · exact sub_eq_zero.mp (hr _ _ hs)
    · exact sub_eq_zero.mp (hr _ _ ((add_comm _ _).trans hs))
  rw [he]
  exact isIntegral_one

theorem unique (x : Concentration (Fin 2)) (hx : x.Positive) :
    N.IsMassActionSteadyState rates x ↔ x = fun _ => 1 := by
  constructor
  · intro hs
    have h := hs 0
    rw [← Network.eval_steadyStatePolynomial, polynomial, ite_eq_left rfl, map_mul,
      map_add, map_pow, map_pow, map_sub, map_sub, map_one, eval_X, eval_X] at h
    have he := (mul_eq_zero.mp h).resolve_left (hx 0).ne'
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0 - 1),sq_nonneg (x 1 - 1)]
  · rintro rfl s
    rw [← Network.eval_steadyStatePolynomial, polynomial]
    split <;> simp

/-- All queries, without a degree bound on either input complex. -/
theorem every_ratio (a b : Complex (Fin 2)) : Feasible N rates ∧ RatioCert N rates a b := by
  have hf : Feasible N rates := ⟨_,fun _ => one_pos,(unique _ (fun _ => one_pos)).mpr rfl⟩
  have h : Fixed N rates a b := by
    refine ⟨1,one_pos,fun x hx hs => ?_⟩
    rw [(unique x hx).mp hs]
    simp [Complex.massActionMonomial]
  exact ⟨hf,((finite_ratio N rates algebraic a b).mp ⟨hf,h⟩).2⟩

end
end CRNT.Examples.RealRatioSquares
