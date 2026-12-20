import CRNT.Design.PolynomialDrift
import CRNT.Algebra.SteadyStateIdeal

/-! # Bounds for repeated Lie differentiation of mass-action polynomials

A polynomial expression of degree at most n with absolute majorant B on
the box of radius R has a Lie derivative of degree at most n+d and
majorant B n M, where d and M bound the coordinate polynomials of the field.
-/

noncomputable section
namespace CRNT.Dynamical
open MvPolynomial
variable {S : Type} [Fintype S] [DecidableEq S]

def lie (N : Network S) (k : N.RateConstants) (p : MvPolynomial S ℝ) :=
  ∑ i, pderiv i p * N.steadyStatePolynomial k i

theorem eval_lie (N : Network S) (k : N.RateConstants) (p : MvPolynomial S ℝ)
    (x : Concentration S) : eval x (lie N k p) = drift N k p x := by
  simp [lie,drift,slope,Network.eval_steadyStatePolynomial]

/-- Degree and weighted absolute coefficient bounds, certified by an expression tree. -/
inductive Major (R : ℝ) : MvPolynomial S ℝ → ℕ → ℝ → Prop
  | const (a : ℝ) : Major R (C a) 0 |a|
  | var (i : S) : Major R (X i) 1 R
  | add {p q n A B} : Major R p n A → Major R q n B → Major R (p+q) n (A+B)
  | mul {p q n m A B} : Major R p n A → Major R q m B → Major R (p*q) (n+m) (A*B)
  | mono {p n m A B} : Major R p n A → n ≤ m → A ≤ B → Major R p m B

namespace Major
variable {R A : ℝ} {p : MvPolynomial S ℝ} {n : ℕ}
omit [DecidableEq S] [Fintype S] in
theorem exists_bound (R : ℝ) (p : MvPolynomial S ℝ) : ∃ n A, Major R p n A := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨_,_,.const a⟩
  | add p q hp hq =>
    obtain ⟨n,_,hn⟩ := hp
    obtain ⟨m,_,hm⟩ := hq
    exact ⟨max n m,_,.add (.mono hn (le_max_left _ _) le_rfl) (.mono hm (le_max_right _ _) le_rfl)⟩
  | mul_X p i hp =>
    obtain ⟨_,_,h⟩ := hp
    exact ⟨_,_,.mul h (.var i)⟩

omit [DecidableEq S] [Fintype S] in
theorem bound (h : Major R p n A) {x : Concentration S} (hx : ∀ i, |x i| ≤ R) :
    |eval x p| ≤ A := by
  induction h with
  | const => simp
  | var i => simpa using hx i
  | add _ _ a b => rw [map_add]; exact (abs_add_le _ _).trans (add_le_add a b)
  | mul _ _ a b =>
    rw [map_mul,abs_mul]
    exact mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
  | mono _ _ hB ih => exact ih.trans hB

omit [DecidableEq S] [Fintype S] in
theorem nonneg (h : Major R p n A) (hR : 1 ≤ R) : 0 ≤ A :=
  (abs_nonneg _).trans (h.bound (x := 0) (by intro i; simp; linarith))

variable {N : Network S} {k : N.RateConstants}

theorem field (N : Network S) (k : N.RateConstants) (R : ℝ) :
    ∃ d : ℕ, ∃ M : ℝ, 1 ≤ d ∧ 1 ≤ M ∧ ∀ i, Major R (N.steadyStatePolynomial k i) d M := by
  choose n A h using fun i => exists_bound R (N.steadyStatePolynomial k i)
  refine ⟨1 + ∑ i, n i,1 + ∑ i, |A i|,by omega,le_add_of_nonneg_right (by positivity),fun i =>
    .mono (h i) ?_ ?_⟩
  · have hi := Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · linarith [Finset.single_le_sum (f := fun j => |A j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ i), le_abs_self (A i)]

theorem step {d : ℕ} {M : ℝ} (hR : 1 ≤ R) (hm : 1 ≤ M)
    (hf : ∀ i, Major R (N.steadyStatePolynomial k i) d M) (h : Major R p n A) :
    Major R (lie N k p) (n+d) (A*n*M) := by
  have hm0 : 0 ≤ M := by linarith
  induction h with
  | const a =>
    simp [lie]
    simpa using (Major.const (S := S) (R := R) 0).mono (Nat.zero_le d) le_rfl
  | var i =>
    have he : lie N k (X i) = N.steadyStatePolynomial k i := by
      unfold lie
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [pderiv_X_of_ne (Ne.symm hj)]
      · simp
    rw [he]
    exact .mono (hf i) (by omega) (by simp; nlinarith)
  | @add p q n A B _ _ hp hq =>
    have he : lie N k (p+q) = lie N k p + lie N k q := by
      simp [lie,add_mul,Finset.sum_add_distrib]
    rw [he]
    exact .mono (.add hp hq) le_rfl (by apply le_of_eq; ring)
  | @mul p q n m A B hp hq ha hb =>
    have he : lie N k (p*q) = lie N k p * q + p * lie N k q := by
      simp only [lie,pderiv_mul,add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    refine .mono (.add ((ha.mul hq).mono (m := n+m+d) (by omega) le_rfl)
      ((hp.mul hb).mono (by omega) le_rfl)) le_rfl ?_
    push_cast
    apply le_of_eq; ring
  | mono hp hn hA ih =>
    exact .mono ih (by omega) (mul_le_mul_of_nonneg_right
      (mul_le_mul hA (by exact_mod_cast hn) (by positivity) ((hp.nonneg hR).trans hA)) hm0)

end Major
end CRNT.Dynamical
