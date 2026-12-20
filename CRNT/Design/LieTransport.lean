import CRNT.Design.LieGrowth
import CRNT.Design.ConservativeFlowTransfer
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Transport of polynomial tests

Any bounded linear map killing all polynomial drifts is unchanged by forward
transport. The time radius in the local argument is independent of the test.
This is essential to extend from polynomials to continuous functions before
iterating the estimate.
-/

noncomputable section
namespace CRNT.Dynamical
open MeasureTheory Set Filter MvPolynomial
open scoped Topology
variable {S : Type} [Fintype S] [DecidableEq S]
  {N : Network S} {k : N.RateConstants} {K : Set (Concentration S)}

omit [Fintype S] [DecidableEq S] in
def poly (K : Set (Concentration S)) : MvPolynomial S ℝ →ₐ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => eval x.val p, (MvPolynomial.continuous_eval p).comp continuous_subtype_val⟩
  map_one' := by ext x; exact map_one (eval x.val)
  map_zero' := by ext x; exact map_zero (eval x.val)
  map_add' p q := by ext x; exact map_add (eval x.val) p q
  map_mul' p q := by ext x; exact map_mul (eval x.val) p q
  commutes' a := by ext x; change eval x.val (C a) = a; simp

variable [CompactSpace K] {φ : Forward K}

omit [Fintype S] [DecidableEq S] in
private theorem dense_poly (f : C(K, ℝ)) :
    f ∈ closure ((poly K).range : Set C(K, ℝ)) := by
  apply ContinuousMap.continuousMap_mem_subalgebra_closure_of_separatesPoints
  intro x y hxy
  have hi : ∃ i, x.val i ≠ y.val i := by
    by_contra! h
    exact hxy (Subtype.ext (funext h))
  obtain ⟨i,hi⟩ := hi
  refine ⟨_,⟨_,⟨X i,rfl⟩,rfl⟩,?_⟩
  change eval x.val (X i) ≠ eval y.val (X i)
  simpa using hi

theorem Solves.transport (sol : Solves N k φ) (p : MvPolynomial S ℝ) {t : ℝ} (ht : 0 ≤ t) :
    φ.orbit (poly K p) t - poly K p =
      ∫ s in (0:ℝ)..t, φ.orbit (poly K (lie N k p)) s := by
  ext x
  have he := (ContinuousMap.evalCLM ℝ (M := ℝ) x).intervalIntegral_comp_comm
    ((φ.orbit (poly K (lie N k p))).continuous.intervalIntegrable (μ := volume) 0 t)
  refine Eq.trans ?_ he
  let X := fun s => (φ.run (s,x)).val
  have hx : Continuous X := by unfold X; fun_prop
  change eval (X t) p - eval x.val p = ∫ s in (0:ℝ)..t, eval (X s) (lie N k p)
  have h0 : X 0 = x.val := congrArg Subtype.val (φ.start x)
  rw [← h0]
  symm
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    ((MvPolynomial.continuous_eval p).comp hx).continuousOn (fun s hs => ?_)
    (((MvPolynomial.continuous_eval _).comp hx).intervalIntegrable _ _)
  rw [eval_lie]
  exact along p (sol.ode x s hs.1)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (Q : C(K, ℝ) →L[ℝ] E)

private theorem iteration {R M : ℝ} {d : ℕ} (sol : Solves N k φ)
    (hQ : ∀ p, Q (poly K (lie N k p)) = 0) (hR : 1 ≤ R)
    (hx : ∀ x : K, ∀ i, |x.val i| ≤ R) (hm : 1 ≤ M)
    (hf : ∀ i, Major R (N.steadyStatePolynomial k i) d M) (n : ℕ) :
    ∀ (m : ℕ) (p : MvPolynomial S ℝ) (A : ℝ), Major R p (m*d) A → ∀ t : ℝ, 0 ≤ t →
    ‖Q (φ.orbit (poly K p) t - poly K p)‖ ≤
      2 * ‖Q‖ * A * ((m+n).choose n : ℝ) * ((d:ℝ)*M)^n * t^n := by
  induction n with
  | zero =>
    intro m p A h t _
    have hA := h.nonneg hR
    have h1 := (ContinuousMap.norm_le (poly K p) hA).mpr fun x => h.bound (hx x)
    have h2 := (ContinuousMap.norm_le (φ.orbit (poly K p) t) hA).mpr fun x =>
      h.bound (hx (φ.run (t,x)))
    refine (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add h2 h1)) (norm_nonneg Q)).trans ?_)
    simp; linarith
  | succ n ih =>
    intro m p A h t ht
    let L := (d:ℝ)*M
    let B := A * (m+1 : ℝ) * L
    have hA := h.nonneg hR
    have hM : 0 ≤ M := by linarith
    have hB : Major R (lie N k p) ((m+1)*d) B := by
      rw [Nat.succ_mul]
      refine (Major.step hR hm hf h).mono le_rfl ?_
      unfold B L
      push_cast
      nlinarith [show 0 ≤ A * d * M by positivity]
    let f := φ.orbit (poly K (lie N k p))
    let J := 2 * ‖Q‖ * B * ((m+1+n).choose n : ℝ) * L^n
    rw [sol.transport p ht, ← Q.intervalIntegral_comp_comm (f.continuous.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_integral_norm ht).trans ?_
    have hi : ∀ s ∈ Icc 0 t, ‖Q (f s)‖ ≤ J * s^n := by
      intro s hs
      have hh := ih (m+1) _ _ hB s hs.1
      rw [map_sub,hQ,sub_zero] at hh
      exact hh
    refine (intervalIntegral.integral_mono_on ht
      ((Q.continuous.comp f.continuous).norm.intervalIntegrable _ _)
      ((show Continuous (fun s : ℝ => J * s^n) by fun_prop).intervalIntegrable _ _) hi).trans ?_
    rw [intervalIntegral.integral_const_mul,integral_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
    have hc : ((m+1+n).choose n : ℝ) * (m+1 : ℝ) =
        ((m+(n+1)).choose (n+1) : ℝ) * (n+1 : ℝ) := by
      have h' := Nat.choose_succ_right_eq (m+1+n) n
      rw [show m+1+n-n = m+1 by omega,show m+1+n = m+(n+1) by omega] at h'
      rw [show m+1+n = m+(n+1) by omega]
      exact_mod_cast h'.symm
    apply le_of_eq
    unfold J B L
    rw [← mul_div_assoc, div_eq_iff (by positivity)]
    linear_combination 2 * ‖Q‖ * A * (d*M)^(n+1) * t^(n+1) * hc

private theorem local_transport (sol : Solves N k φ)
    (hQ : ∀ p, Q (poly K (lie N k p)) = 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 ≤ t → t < δ → ∀ g, Q (φ.orbit g t) = Q g := by
  have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨R,hr⟩ := hk.exists_bound_of_continuousOn continuous_id.continuousOn
  have hx : ∀ x : K, ∀ i, |x.val i| ≤ max 1 R := fun x i =>
    (norm_le_pi_norm x.val i).trans ((hr _ x.property).trans (le_max_right _ _))
  obtain ⟨d,M,hd,hm,hf⟩ := Major.field N k (max 1 R)
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm' : 0 < M := by linarith
  refine ⟨1/(2*d*M),by positivity,fun t ht ht' g => ?_⟩
  let U := ContinuousMap.compCLM ℝ ℝ (show C(K,K) from φ.run.curry t)
  change Q (U g) = Q g
  refine closure_minimal (s := ((poly K).range : Set C(K,ℝ)))
    (t := {f | Q (U f) = Q f}) ?_
    (isClosed_eq (Q.continuous.comp U.continuous) Q.continuous) (dense_poly g)
  rintro _ ⟨p,rfl⟩
  change Q (φ.orbit (poly K p) t) = Q (poly K p)
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  obtain ⟨m,A,ha⟩ := Major.exists_bound (max 1 R) p
  have hA := ha.nonneg (le_max_left _ _)
  have h : Major (max 1 R) p (m*d) A := ha.mono (Nat.le_mul_of_pos_right _ hd) le_rfl
  have hlt : 2 * (d:ℝ) * M * t < 1 := by
    rw [mul_comm]; exact (lt_div_iff₀ (by positivity)).mp ht'
  have hu := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt).const_mul
    (2 * ‖Q‖ * A * 2^m)
  rw [mul_zero] at hu
  refine le_antisymm (ge_of_tendsto hu (Eventually.of_forall fun n => ?_)) (norm_nonneg _)
  refine (iteration Q sol hQ (le_max_left _ _) hx hm hf n m p A h t ht).trans ?_
  have hi : ((m+n).choose n : ℝ) ≤ 2^(m+n) := by exact_mod_cast Nat.choose_le_two_pow (m+n) n
  calc
    _ ≤ 2 * ‖Q‖ * A * 2^(m+n) * ((d:ℝ)*M)^n * t^n := by gcongr
    _ = _ := by rw [pow_add]; simp only [mul_pow]; ring

/-- A bounded linear map that vanishes on polynomial Lie derivatives
is invariant under every forward time map. -/
theorem Solves.transport_eq (sol : Solves N k φ)
    (hQ : ∀ p, Q (poly K (lie N k p)) = 0) (g : C(K,ℝ)) {t : ℝ} (ht : 0 ≤ t) :
    Q (φ.orbit g t) = Q g := by
  obtain ⟨δ,hδ,hu⟩ := local_transport Q sol hQ
  obtain ⟨n,hn⟩ := exists_lt_nsmul hδ t
  rw [nsmul_eq_mul] at hn
  have hn' : 0 < (n:ℝ) := pos_of_mul_pos_left (ht.trans_lt hn) hδ.le
  let r := t/n
  have hr : 0 ≤ r := div_nonneg ht hn'.le
  have hr' : r < δ := (div_lt_iff₀ hn').mpr (by rwa [mul_comm])
  have hall : ∀ j : ℕ, Q (φ.orbit g (j*r)) = Q g := by
    intro j
    induction j with
    | zero =>
      have hz : φ.orbit g (0*r) = g := by
        ext x
        change g (φ.run (0*r,x)) = g x
        rw [zero_mul,φ.start]
      simpa using congrArg Q hz
    | succ j ih =>
      have he : φ.orbit g ((↑(j+1 : ℕ):ℝ)*r) = φ.orbit (φ.orbit g (j*r)) r := by
        ext x
        change g (φ.run ((↑(j+1 : ℕ):ℝ)*r,x)) = g (φ.run (j*r,φ.run (r,x)))
        rw [φ.advance _ _ (by positivity) hr,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      rw [he,hu r hr hr',ih]
  simpa only [r,mul_div_cancel₀ _ hn'.ne'] using hall n

end CRNT.Dynamical
