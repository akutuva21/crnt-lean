import CRNT.Design.BranchSquares
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A univariate nonnegative real polynomial is a sum of polynomial squares

Subtract its global minimum, divide by the square of the corresponding linear
factor, and recurse. The quotient is nonnegative at the minimizer by continuity.
-/

namespace CRNT.RatioClosure.RealCertificate
open Polynomial Filter Topology

private theorem constant_sq {r : ℝ} (hr : 0 ≤ r) : IsSumSq (C r) := by
  have he : C r = C (Real.sqrt r) * C (Real.sqrt r) := by
    rw [← map_mul,← sq,Real.sq_sqrt hr]
  rw [he]
  exact IsSumSq.mul_self _

theorem nonneg_univariate (p : ℝ[X]) (h : ∀ t : ℝ, 0 ≤ p.eval t) : IsSumSq p := by
  by_cases hn : p.natDegree = 0
  · obtain ⟨r,rfl⟩ := natDegree_eq_zero.mp hn
    exact constant_sq (by simpa using h 0)
  have hd := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hn)
  have ht : Tendsto (fun x => p.eval x) (cocompact ℝ) atTop := by
    have he := p.tendsto_norm_atTop hd (z := id) tendsto_norm_cobounded_atTop
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (h _),Metric.cobounded_eq_cocompact] using he
  obtain ⟨a,ha⟩ := p.continuous.exists_forall_le ht
  have hm : IsLocalMin (fun x => p.eval x) a := Filter.Eventually.of_forall ha
  have hder := hm.hasDerivAt_eq_zero (p.hasDerivAt a)
  obtain ⟨q,hq⟩ := dvd_iff_isRoot.mpr
    (show (p - C (p.eval a)).IsRoot a by simp [IsRoot.def])
  have e := congrArg (fun r : ℝ[X] => (derivative r).eval a) hq
  have he : q.IsRoot a := by
    simpa [IsRoot.def,derivative_mul,hder] using e.symm
  obtain ⟨r,hr⟩ := dvd_iff_isRoot.mpr he
  have eq : p - C (p.eval a) = (X - C a)^2 * r := by rw [hq,hr,sq,mul_assoc]
  have hrn : ∀ t : ℝ, 0 ≤ r.eval t := by
    intro t
    have : (𝓝[{a}ᶜ] t).NeBot := by
      by_cases hta : t = a
      · subst t; infer_instance
      rw [nhdsWithin_eq_nhds.mpr (isOpen_compl_singleton.mem_nhds hta)]
      infer_instance
    apply ge_of_tendsto ((r.continuous.continuousAt (x := t)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {a}ᶜ)))
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x ≠ a := hx
    have hh := congrArg (eval x) eq
    simp only [eval_sub,eval_C,eval_mul,eval_pow,eval_X] at hh
    exact nonneg_of_mul_nonneg_right (hh ▸ sub_nonneg.mpr (ha x) :
      0 ≤ (x-a)^2 * eval x r) (sq_pos_of_ne_zero (sub_ne_zero.mpr hx'))
  have ih := nonneg_univariate r hrn
  have heq : p = C (eval a p) + (X-C a)^2 * r := by rw [← eq]; ring
  rw [heq,sq]
  exact (constant_sq (h a)).add ((IsSumSq.mul_self _).mul ih)
termination_by p.natDegree
decreasing_by
  by_cases hz : r = 0
  · rw [hz,natDegree_zero]; exact Nat.pos_of_ne_zero hn
  have hd' := natDegree_sub_le p (C (eval a p))
  rw [eq,natDegree_mul (pow_ne_zero 2 (X_sub_C_ne_zero a)) hz,
    natDegree_pow,natDegree_X_sub_C,natDegree_C] at hd'
  omega

end CRNT.RatioClosure.RealCertificate
