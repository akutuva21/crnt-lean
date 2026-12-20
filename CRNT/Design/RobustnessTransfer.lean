import CRNT.Design.DynamicalCompleteness
import CRNT.Design.PolynomialDrift

/-! # Stationary robustness from deterministic polynomial tests

For a compact concentration set K use the Liouville constraints on all
polynomials. A centered output with zero mean for all such probabilities
has stationary mean at most ε + C(ε)/V in absolute value, uniformly over
all volume-scaled CME laws supported in K. An exact pair of certificates
gives O(1/V) without any uniqueness or mixing hypothesis.
-/

noncomputable section
namespace CRNT.Dynamical
open Set MeasureTheory MvPolynomial Filter
open scoped Topology
variable {S : Type} [Fintype S] [DecidableEq S]
variable (N : Network S) (k : N.RateConstants) (K : Set (Concentration S))

theorem continuous_drift (p : MvPolynomial S ℝ) : Continuous (drift N k p) := by
  unfold drift slope
  apply continuous_finsetSum
  intro i _
  apply (MvPolynomial.continuous_eval _).mul
  change Continuous (fun x : Concentration S => ∑ r, N.massActionRate k r x * N.reactionVector r i)
  unfold Network.massActionRate Complex.massActionMonomial
  fun_prop

def tests : MvPolynomial S ℝ →ₗ[ℝ] C(K, ℝ) where
  toFun p := ⟨fun x => drift N k p x, (continuous_drift N k p).comp continuous_subtype_val⟩
  map_add' p q := by ext x; exact slope_add _ _ _ _
  map_smul' a p := by
    ext x
    change drift N k (a • p) x = a * drift N k p x
    simp [drift, slope, MvPolynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc]

/-- The stationary Liouville equations on polynomial observables. -/
def Balanced (μ : Measure K) : Prop :=
  ∀ p : MvPolynomial S ℝ, ∫ x : K, drift N k p x ∂μ = 0

def Bound (h : Concentration S → ℝ) (ε : ℝ) : Prop :=
  ∃ p : MvPolynomial S ℝ, ∀ x ∈ K, drift N k p x ≤ h x + ε

def Regulated (h : Concentration S → ℝ) : Prop :=
  ∀ μ : Measure K, IsProbabilityMeasure μ → Balanced N k K μ →
    ∫ x : K, h x ∂μ = 0

theorem complete [CompactSpace K] {h : Concentration S → ℝ} (hc : Continuous h) :
    Regulated N k K h ↔ ∀ ε : ℝ, 0 < ε →
      Bound N k K h ε ∧ Bound N k K (-h) ε := by
  let H : C(K, ℝ) := ⟨fun x => h x, hc.comp continuous_subtype_val⟩
  have hs : ∀ μ : Measure K, Balanced N k K μ ↔ Stationary (tests N k K).range μ := by
    intro μ
    constructor
    · rintro hb _ ⟨p,rfl⟩
      exact hb p
    · exact fun hb p => hb _ ⟨p,rfl⟩
  unfold Regulated
  simp_rw [hs]
  refine (setpoint_iff (tests N k K).range H).symm.trans ?_
  constructor
  · rintro ⟨ha,hb⟩ ε he
    obtain ⟨_,⟨p,rfl⟩,hp⟩ := ha ε he
    obtain ⟨_,⟨q,rfl⟩,hq⟩ := hb ε he
    exact ⟨⟨p,fun x hx => hp ⟨x,hx⟩⟩,⟨q,fun x hx => hq ⟨x,hx⟩⟩⟩
  · intro hε
    constructor
    · intro ε he
      obtain ⟨p,hp⟩ := (hε ε he).1
      exact ⟨_,⟨p,rfl⟩,fun x => hp x x.property⟩
    · intro ε he
      obtain ⟨q,hq⟩ := (hε ε he).2
      exact ⟨_,⟨q,rfl⟩,fun x => hq x x.property⟩

/-- A probability solving the countable master equation with densities in K. -/
structure Law {V : ℝ} (hV : 0 < V) (π : (S → ℕ) → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ π n
  total : HasSum π 1
  balance : N.IsCMEStationary (N.volumeScale k V hV) π
  support : ∀ n, π n ≠ 0 → density V n ∈ K

def mean (V : ℝ) (π : (S → ℕ) → ℝ) (h : Concentration S → ℝ) :=
  ∑' n, π n * h (density V n)

variable {N k K} {V : ℝ} {π : (S → ℕ) → ℝ} {hV : 0 < V}
  {h : Concentration S → ℝ} {ε : ℝ}

theorem Law.finite [CompactSpace K] (l : Law N k K hV π) :
    ∃ s : Finset (S → ℕ), ∀ n ∉ s, π n = 0 := by
  obtain ⟨M,hM⟩ := (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).exists_bound_of_continuousOn
    (continuous_id.continuousOn)
  refine ⟨Fintype.piFinset (fun _ : S => Finset.Iic ⌈M * V⌉₊), fun n hn => ?_⟩
  by_contra hne
  apply hn
  apply Fintype.mem_piFinset.mpr
  intro i
  apply Finset.mem_Iic.mpr
  have hi := (norm_le_pi_norm (density V n) i).trans (hM _ (l.support n hne))
  rw [Real.norm_eq_abs] at hi
  exact Nat.cast_le.mp (((div_le_iff₀ hV).mp ((le_abs_self _).trans hi)).trans (Nat.le_ceil _))

theorem Law.lower [CompactSpace K] (l : Law N k K hV π) (p : (S → ℕ) → ℝ)
    (hb : ∀ n, π n ≠ 0 →
      N.observableGenerator (N.volumeScale k V hV) p n ≤ h (density V n) + ε) :
    -ε ≤ mean V π h := by
  obtain ⟨s,hs⟩ := l.finite
  have hz := N.tsum_mul_observableGenerator_eq_zero _ l.balance p
    (fun _ => summable_of_ne_finset_zero (s := s) fun n hn => by simp [hs n hn])
    (fun _ => summable_of_ne_finset_zero (s := s) fun n hn => by simp [hs n hn])
  rw [tsum_eq_sum (s := s) fun n hn => by simp [hs n hn]] at hz
  have ht := l.total.tsum_eq
  rw [tsum_eq_sum hs] at ht
  unfold mean
  rw [tsum_eq_sum (s := s) fun n hn => by simp [hs n hn]]
  have hi : ∑ n ∈ s, π n * N.observableGenerator (N.volumeScale k V hV) p n ≤
      ∑ n ∈ s, π n * (h (density V n) + ε) := by
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hn : π n = 0
    · simp [hn]
    exact mul_le_mul_of_nonneg_left (hb n hn) (l.nonneg n)
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, ht, hz, one_mul] at hi
  linarith

theorem Bound.stationary [CompactSpace K] (b : Bound N k K h ε) :
    ∃ B : ℝ, ∀ {V : ℝ} (hv : 0 < V), 1 ≤ V → ∀ {π}, Law N k K hv π →
      -(ε + B / V) ≤ mean V π h := by
  obtain ⟨p,hp⟩ := b
  obtain ⟨E,hE,he⟩ := generatorExpansion N k p
  have hk := isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)
  obtain ⟨B,hB⟩ := (hk.prod (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn
    hE.continuousOn
  refine ⟨B, fun {V} hv h1 {π} l => l.lower (fun n => eval (density V n) p) (fun n hn => ?_)⟩
  have hx := l.support n hn
  have hi := hB (density V n,V⁻¹) ⟨hx, inv_nonneg.mpr hv.le, inv_le_one_of_one_le₀ h1⟩
  rw [he, ← add_assoc, div_eq_inv_mul]
  exact add_le_add (hp _ hx) (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hi) (by positivity))

theorem stationary_bound [CompactSpace K] (b : Bound N k K h ε ∧ Bound N k K (-h) ε) :
    ∃ B : ℝ, ∀ {V : ℝ} (hv : 0 < V), 1 ≤ V → ∀ {π}, Law N k K hv π →
      |mean V π h| ≤ ε + B / V := by
  obtain ⟨A,hA⟩ := b.1.stationary
  obtain ⟨B,hB⟩ := b.2.stationary
  refine ⟨max A B, fun {V} hv h1 {π} l => abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_trans (neg_le_neg (by gcongr; exact le_max_left _ _)) (hA hv h1 l)
  · have hi := hB hv h1 l
    have he : mean V π (-h) = -mean V π h := by simp [mean, tsum_neg]
    rw [he, neg_le_neg_iff] at hi
    exact hi.trans (by gcongr; exact le_max_right _ _)

theorem Regulated.transfer [CompactSpace K] (hr : Regulated N k K h) (hc : Continuous h)
    (hε : 0 < ε) : ∀ᶠ V : ℝ in atTop, ∀ (hv : 0 < V) {π}, Law N k K hv π →
      |mean V π h| < ε := by
  obtain ⟨B,hB⟩ := stationary_bound ((complete N k K hc).mp hr _ (half_pos hε))
  have ht : Tendsto (fun V : ℝ => B / V) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_ge_atTop 1, ht.eventually (gt_mem_nhds (half_pos hε))]
    with V h1 he hv π l
  exact (hB hv h1 l).trans_lt (by change B / V < ε/2 at he; linarith)

end CRNT.Dynamical
