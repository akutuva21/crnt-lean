import CRNT.Stochastic.ConservativeLLN
import CRNT.Stochastic.StationaryIdentity
import CRNT.Stochastic.InvariantMoments
import CRNT.Stochastic.ProductFormErgodic
import CRNT.Stochastic.MinimalSemigroupErgodic
import CRNT.Equilibria.CompatibilityClass

/-!
# Anchored stationary laws for large-volume weakly reversible CRNs

Foundation module for exponential stationary permanence (`docs/stochastic-permanence-plan.md`,
Milestone 1). Provides:
* `InvariantOn`, `outsideMass`, `Target`, `ConservativeGoal`, `GeneralGoal`: the exact target
  statements.
* `edge_flow_le`, `robust_cap`, `saturated_cap`, `averaged_variation`: point-balance and
  capped-generator inequalities.
* `reachPos_iff_of_rates`, `sub_mem_stoichiometricSubspace_of_reachPos`: rate-independence of
  positive-rate reachability and stoichiometric displacement of reachable counts.
* `exists_invariantOn_of_conservative`, `isCMEStationary_of_invariantOn_of_conservative`:
  existence of an anchored invariant probability on `reachClass` for conservative weakly reversible
  networks, and its CME stationarity.
* `tsum_mul_observableGenerator_eq_zero_of_finite_support`,
  `tsum_mul_observableGenerator_eq_zero_of_eventually_const`: finite-support centered-test
  stationarity identity requiring no moment assumptions on the stationary law.
-/

open Filter Set
open scoped BigOperators Topology

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [Fintype S] [DecidableEq S]

/-- The actual minimal semigroup on the class of the indicated count. -/
def InvariantOn (N : Network S) (k : N.RateConstants) (o : S → ℕ)
    (p : (S → ℕ) → ℝ) : Prop :=
  (∀ n, 0 ≤ p n) ∧ HasSum p 1 ∧
  (∀ n, ¬ (N.jumpSystem k).ReachPos o n → p n = 0) ∧
  (∀ t : ℝ, 0 ≤ t → ∀ m, ∑' n, p n * N.transition k t n m = p m)

noncomputable def outsideMass (p : (S → ℕ) → ℝ) (V lo hi : ℝ) : ℝ := by
  classical
  exact ∑' n, if ∃ i, (n i : ℝ) / V < lo ∨ hi < (n i : ℝ) / V then p n else 0

/-- Real volumes, one count anchor per volume. The cutoff is uniform over the
stationary laws of each indicated class. No uniformity over limiting points or rates. -/
def Target (N : Network S) (k : N.RateConstants) : Prop :=
  ∀ (o : ℝ → S → ℕ) (x : Concentration S), x.Positive →
    (∀ i, Tendsto (fun V : ℝ => (o V i : ℝ) / V) atTop (𝓝 (x i))) →
    ∃ lo hi c : ℝ, 0 < lo ∧ lo ≤ hi ∧ 0 < c ∧
      ∀ᶠ V : ℝ in atTop, ∃ h : 0 < V,
        let law := InvariantOn N (N.volumeScale k V h) (o V)
        (∃ p, law p) ∧ (∀ p, law p → outsideMass p V lo hi ≤ Real.exp (-c * V))

def ConservativeGoal : Prop :=
  ∀ (Species : Type) [Fintype Species] [DecidableEq Species] (N : Network Species),
    N.WeaklyReversible → N.IsConservative → ∀ k, Target N k

def GeneralGoal : Prop :=
  ∀ (Species : Type) [Fintype Species] [DecidableEq Species] (N : Network Species),
    N.WeaklyReversible → ∀ k, Target N k

/-! ### Point-balance and capped-generator inequalities -/

/-- Single-step comparison for a legal firing, including multiple labels and loops. -/
theorem edge_flow_le (N : Network S) (k : N.RateConstants)
    {p : (S → ℕ) → ℝ} (hp : ∀ n, 0 ≤ p n) (hb : N.IsCMEStationary k p)
    {n : S → ℕ} {r : N.R} (hen : N.Enabled n r) :
    p n * N.stochasticMassActionRate k n r ≤
      p (N.fireCount n r) * ∑ s, N.stochasticMassActionRate k (N.fireCount n r) s := by
  classical
  have hnn : ∀ s ∈ Finset.univ, 0 ≤ N.cmeInflow k p (N.fireCount n r) s := by
    intro s _
    unfold cmeInflow
    split
    · exact mul_nonneg (hp _) (N.stochasticMassActionRate_nonneg k _ _)
    · exact le_rfl
  rw [← hb]
  refine le_trans ?_ (Finset.single_le_sum hnn (Finset.mem_univ r))
  simp only [cmeInflow, ite_eq_left (N.target_le_fireCount hen), N.predCount_fireCount hen, le_refl]

/-- A common row inequality remains useful after capping the test. -/
theorem robust_cap {ι : Type} [Fintype ι] (q y : ι → ℝ) (D L b δ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) (hD : D < L)
    (hrow : ∀ a : ι → ℝ, (∀ i, 1 - δ ≤ a i ∧ a i ≤ 1 + δ) →
      ∑ i, a i * q i * (y i - D) ≤ b) :
    (∑ i, q i * (min (y i) L - min D L)) +
      δ * ∑ i, q i * |min (y i) L - min D L| ≤ b := by
  let a := fun i => if D ≤ min (y i) L then 1 + δ else 1 - δ
  have ha : ∀ i, 1 - δ ≤ a i ∧ a i ≤ 1 + δ := by
    intro i
    dsimp [a]
    split <;> constructor <;> linarith
  rw [min_eq_left hD.le, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) (hrow a ha)
  calc
    _ = a i * q i * (min (y i) L - D) := by
      dsimp [a]
      split
      · next h => rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
      · next h => rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge h))]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub (min_le_left _ _) le_rfl)
      (mul_nonneg (le_trans (sub_nonneg.mpr hδ1) (ha i).1) (hq i))

/-- At saturated states, downward variation is paid for by the drift itself. -/
theorem saturated_cap {ι : Type} [Fintype ι] (q y : ι → ℝ) (D L δ : ℝ)
    (hq : ∀ i, 0 ≤ q i) (hδ : δ ≤ 1) (hD : L ≤ D) :
    (∑ i, q i * (min (y i) L - min D L)) +
      δ * ∑ i, q i * |min (y i) L - min D L| ≤ 0 := by
  rw [min_eq_right hD, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro i _
  have h := sub_nonpos.mpr (min_le_right (y i) L)
  rw [abs_of_nonpos h]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sub_nonneg.mpr hδ) (hq i)) h]

/-- Averaging step for tests constant off a finite set. -/
theorem averaged_variation (N : Network S) (k : N.RateConstants)
    {p : (S → ℕ) → ℝ} (hp : ∀ n, 0 ≤ p n) (hb : N.IsCMEStationary k p)
    (f g b : (S → ℕ) → ℝ) (δ : ℝ)
    (h1 : ∀ r, Summable fun n => p n * N.stochasticMassActionRate k n r * f n)
    (h2 : ∀ r, Summable fun n => p n * N.stochasticMassActionRate k n r * f (N.fireCount n r))
    (hg : Summable fun n => p n * g n) (hs : Summable fun n => p n * b n)
    (h : ∀ n, N.observableGenerator k f n + δ * g n ≤ b n) :
    δ * ∑' n, p n * g n ≤ ∑' n, p n * b n := by
  have hL : Summable fun n => p n * N.observableGenerator k f n := by
    have he : (fun n => p n * N.observableGenerator k f n) =
        (fun n => ∑ r, (p n * N.stochasticMassActionRate k n r * f (N.fireCount n r) -
          p n * N.stochasticMassActionRate k n r * f n)) := by
      funext n
      rw [observableGenerator, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [he]
    exact summable_sum fun r _ => (h2 r).sub (h1 r)
  have hle := (hL.add (hg.mul_left δ)).tsum_le_tsum
    (fun n => show p n * N.observableGenerator k f n + δ * (p n * g n) ≤ p n * b n by
      nlinarith [mul_le_mul_of_nonneg_left (h n) (hp n)]) hs
  rw [hL.tsum_add (hg.mul_left δ), N.tsum_mul_observableGenerator_eq_zero k hb f h1 h2,
    zero_add, tsum_mul_left] at hle
  exact hle

/-! ### Positive-rate reachability and stoichiometric displacement -/

theorem stochasticMassActionRate_pos_iff_enabled (N : Network S) (κ : N.RateConstants)
    (n : S → ℕ) (r : N.R) :
    0 < N.stochasticMassActionRate κ n r ↔ N.Enabled n r := by
  constructor
  · intro hpos
    by_contra hdis
    have h0 := N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hdis
    linarith
  · intro hen
    unfold stochasticMassActionRate
    refine mul_pos (κ.positive r) (Finset.prod_pos fun s _ => ?_)
    exact_mod_cast Nat.descFactorial_pos.mpr (hen s)

/-- Positive-rate reachability depends only on the network, not on the positive rate constants. -/
theorem reachPos_iff_of_rates (N : Network S) (κ₁ κ₂ : N.RateConstants) (n m : S → ℕ) :
    (N.jumpSystem κ₁).ReachPos n m ↔ (N.jumpSystem κ₂).ReachPos n m := by
  have hdir : ∀ (k₁ k₂ : N.RateConstants),
      (N.jumpSystem k₁).ReachPos n m → (N.jumpSystem k₂).ReachPos n m := by
    intro k₁ k₂ h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
        rcases hab with ⟨r, hr, rfl⟩
        have hen : N.Enabled a r := (stochasticMassActionRate_pos_iff_enabled N k₁ a r).mp hr
        exact ih.tail ⟨r, (stochasticMassActionRate_pos_iff_enabled N k₂ a r).mpr hen, rfl⟩
  exact ⟨hdir κ₁ κ₂, hdir κ₂ κ₁⟩

theorem jumpNextCount_cast_sub_eq (N : Network S) {n : S → ℕ} {r : N.R} (hen : N.Enabled n r) :
    (fun s => (N.jumpNextCount n r s : ℝ) - (n s : ℝ)) = N.reactionVector r := by
  funext s
  have hs := hen s
  simp only [jumpNextCount, reactionVector, Reaction.vector]
  have hcast : ((n s - (N.reaction r).source s + (N.reaction r).target s : ℕ) : ℝ) =
      (n s : ℝ) - ((N.reaction r).source s : ℝ) + ((N.reaction r).target s : ℝ) := by
    rw [Nat.cast_add, Nat.cast_sub hs]
  rw [hcast]
  ring

/-- Any count reachable from `o` has real displacement in the stoichiometric subspace. -/
theorem sub_mem_stoichSubspace_of_reachPos (N : Network S) (κ : N.RateConstants)
    {o n : S → ℕ} (h : (N.jumpSystem κ).ReachPos o n) :
    (fun s => (n s : ℝ) - (o s : ℝ)) ∈ N.stoichSubspace := by
  induction h with
  | refl =>
      have : (fun s => (o s : ℝ) - (o s : ℝ)) = 0 := by ext s; simp
      rw [this]
      exact N.stoichSubspace.zero_mem
  | @tail a b _ hab ih =>
      rcases hab with ⟨r, hr, rfl⟩
      have hen : N.Enabled a r := (stochasticMassActionRate_pos_iff_enabled N κ a r).mp hr
      have hrv : N.reactionVector r ∈ N.stoichSubspace :=
        Submodule.subset_span ⟨r, rfl⟩
      have hadd := N.stoichSubspace.add_mem ih hrv
      have heq : (fun s => ((N.jumpNextCount a r s : ℝ) - (o s : ℝ))) =
          (fun s => (a s : ℝ) - (o s : ℝ)) + N.reactionVector r := by
        funext s
        have h1 := congrFun (jumpNextCount_cast_sub_eq N hen) s
        simp only [Pi.add_apply]
        linarith
      change (fun s => ((N.jumpNextCount a r s : ℝ) - (o s : ℝ))) ∈ N.stoichSubspace
      rw [heq]
      exact hadd

/-- Rescaled reachable counts lie in the stoichiometric compatibility class of `o / V`. -/
theorem scaled_sub_mem_stoichSubspace_of_reachPos (N : Network S) (κ : N.RateConstants)
    {o n : S → ℕ} (h : (N.jumpSystem κ).ReachPos o n) (V : ℝ) :
    (fun s => (n s : ℝ) / V - (o s : ℝ) / V) ∈ N.stoichSubspace := by
  have h1 := N.stoichSubspace.smul_mem V⁻¹
    (sub_mem_stoichSubspace_of_reachPos N κ h)
  have heq : (fun s => (n s : ℝ) / V - (o s : ℝ) / V) =
      V⁻¹ • (fun s => (n s : ℝ) - (o s : ℝ)) := by
    funext s; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rwa [heq]

/-- A vector orthogonal to all reaction vectors has constant dot product on a reachable class. -/
theorem dot_eq_of_reachPos_of_orth (N : Network S) (κ : N.RateConstants)
    {a : S → ℝ} (horth : ∀ r : N.R, ∑ s, a s * N.reactionVector r s = 0)
    {o n : S → ℕ} (h : (N.jumpSystem κ).ReachPos o n) :
    ∑ s, a s * (n s : ℝ) = ∑ s, a s * (o s : ℝ) := by
  induction h with
  | refl => rfl
  | @tail c d _ hcd ih =>
      rcases hcd with ⟨r, hr, rfl⟩
      have hen : N.Enabled c r := (stochasticMassActionRate_pos_iff_enabled N κ c r).mp hr
      have hstep : ∑ s, a s * (N.jumpNextCount c r s : ℝ) - ∑ s, a s * (c s : ℝ) = 0 := by
        rw [← Finset.sum_sub_distrib]
        have : ∀ s, a s * (N.jumpNextCount c r s : ℝ) - a s * (c s : ℝ) =
            a s * N.reactionVector r s := fun s => by
          have h1 := congrFun (jumpNextCount_cast_sub_eq N hen) s
          rw [← h1]; ring
        simp_rw [this]
        exact horth r
      change ∑ s, a s * (N.jumpNextCount c r s : ℝ) = ∑ s, a s * (o s : ℝ)
      linarith

/-! ### Finite invariant probability for conservative weakly reversible networks -/

/-- Every conservative weakly reversible network has a unique invariant probability on the
communicating class of any anchor `o`. -/
theorem exists_invariantOn_of_conservative (N : Network S) (κ : N.RateConstants)
    (hWR : N.WeaklyReversible) (hcons : N.IsConservative) (o : S → ℕ) :
    ∃ p : (S → ℕ) → ℝ, InvariantOn N κ o p := by
  classical
  set K := N.reachClass κ hcons o with hKdef
  have hmem : ∀ x, x ∈ K ↔ (N.jumpSystem κ).ReachPos o x := fun x =>
    N.mem_reachClass κ hcons
  have hclosed : (N.jumpSystem κ).ClosedOn K := fun a ha r hr =>
    (hmem _).mpr (((hmem a).mp ha).tail ⟨r, hr, rfl⟩)
  have hne : K.Nonempty := ⟨o, (hmem o).mpr Relation.ReflTransGen.refl⟩
  have hirr : ∀ a ∈ K, ∀ b ∈ K, (N.jumpSystem κ).ReachPos a b := fun a ha b hb =>
    (N.reachPos_symm κ hWR ((hmem a).mp ha)).trans ((hmem b).mp hb)
  obtain ⟨π, hlim, hsum, hinv, _⟩ := (N.jumpSystem κ).exists_ergodic_limit hclosed hne hirr
  let p : (S → ℕ) → ℝ := fun n => if n ∈ K then π n else 0
  have hp0 : ∀ n, 0 ≤ p n := by
    intro n
    dsimp [p]
    split_ifs with hn
    · exact ge_of_tendsto (hlim o ((hmem o).mpr Relation.ReflTransGen.refl) n hn)
        (Filter.eventually_atTop.mpr ⟨0, fun t ht => (N.jumpSystem κ).Pmin_nonneg t ht o n⟩)
    · exact le_rfl
  have hhasSum : HasSum p 1 := by
    rw [← hsum]
    have hfin : HasSum p (∑ b ∈ K, p b) :=
      hasSum_sum_of_ne_finset_zero fun n hn => by simp [p, hn]
    have heq : ∑ b ∈ K, p b = ∑ b ∈ K, π b :=
      Finset.sum_congr rfl fun b hb => by simp [p, hb]
    rwa [heq] at hfin
  have hsupp : ∀ n, ¬ (N.jumpSystem κ).ReachPos o n → p n = 0 := fun n hn => by
    simp [p, mt (hmem n).mp hn]
  have hinv_all : ∀ t : ℝ, 0 ≤ t → ∀ m, ∑' n, p n * N.transition κ t n m = p m := by
    intro t ht m
    have hfin : ∑' n, p n * N.transition κ t n m = ∑ n ∈ K, p n * N.transition κ t n m :=
      tsum_eq_sum fun n hn => by simp [p, hn]
    rw [hfin]
    have hcongr : ∑ n ∈ K, p n * N.transition κ t n m = ∑ n ∈ K, π n * N.transition κ t n m :=
      Finset.sum_congr rfl fun n hn => by simp [p, hn]
    rw [hcongr]
    by_cases hm : m ∈ K
    · simp only [p, hm, ↓reduceIte]
      exact hinv t ht m hm
    · simp only [p, hm, ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn => ?_
      have h0 : N.transition κ t n m = 0 := by
        refine N.transition_eq_zero_of_not_reachPos κ t fun hnm => hm ?_
        exact (hmem m).mpr (((hmem n).mp hn).trans hnm)
      rw [h0, mul_zero]
  exact ⟨p, hp0, hhasSum, hsupp, hinv_all⟩

/-- Any `InvariantOn` law of a conservative network is CME-stationary. -/
theorem isCMEStationary_of_invariantOn_of_conservative (N : Network S) (κ : N.RateConstants)
    (hcons : N.IsConservative) {o : S → ℕ} {p : (S → ℕ) → ℝ}
    (hp : InvariantOn N κ o p) : N.IsCMEStationary κ p := by
  classical
  rcases hp with ⟨hp0, hsum, hsupp, hinv⟩
  set K := N.reachClass κ hcons o
  have hq : Summable fun n => p n * N.exitRate κ n := by
    refine summable_of_ne_finset_zero (s := K) fun n hn => ?_
    have h0 : p n = 0 := hsupp n fun hr => hn ((N.mem_reachClass κ hcons).mpr hr)
    rw [h0, zero_mul]
  exact N.isCMEStationary_of_invariant κ hp0 hsum.summable hinv hq

/-! ### Finite-support centered-test stationarity identity -/

/-- A function with finite support satisfies the CME stationarity identity with no moment
assumptions on the stationary law `p`. -/
theorem tsum_mul_observableGenerator_eq_zero_of_finite_support (N : Network S) (κ : N.RateConstants)
    {p : (S → ℕ) → ℝ} (hb : N.IsCMEStationary κ p) (f : (S → ℕ) → ℝ)
    (hf : {n | f n ≠ 0}.Finite) :
    ∑' n, p n * N.observableGenerator κ f n = 0 := by
  classical
  refine N.tsum_mul_observableGenerator_eq_zero κ hb f ?_ ?_
  · intro r
    refine summable_of_ne_finset_zero (s := hf.toFinset) fun n hn => ?_
    have hfn : f n = 0 := by
      by_contra hne
      exact hn (hf.mem_toFinset.mpr hne)
    rw [hfn, mul_zero]
  · intro r
    let S_pre : Finset (S → ℕ) := hf.toFinset.image (fun m => N.predCount m r)
    refine summable_of_ne_finset_zero (s := S_pre) fun n hn => ?_
    by_cases hen : N.Enabled n r
    · have hfn : f (N.fireCount n r) = 0 := by
        by_contra hne
        have hmem : N.fireCount n r ∈ hf.toFinset := hf.mem_toFinset.mpr hne
        have hpre : n ∈ S_pre := Finset.mem_image.mpr
          ⟨N.fireCount n r, hmem, N.predCount_fireCount hen⟩
        exact hn hpre
      rw [hfn, mul_zero]
    · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled κ n r hen, mul_zero, zero_mul]

/-- Subtracting a constant does not change the backward observable generator. -/
theorem observableGenerator_sub_const (N : Network S) (κ : N.RateConstants)
    (F : (S → ℕ) → ℝ) (C : ℝ) (n : S → ℕ) :
    N.observableGenerator κ (fun m => F m - C) n = N.observableGenerator κ F n := by
  unfold observableGenerator
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- Any observable `F` that equals a constant `C` outside a finite set satisfies
`∑' n, p n * observableGenerator κ F n = 0` with no moment assumptions on `p`. -/
theorem tsum_mul_observableGenerator_eq_zero_of_eventually_const (N : Network S)
    (κ : N.RateConstants) {p : (S → ℕ) → ℝ} (hb : N.IsCMEStationary κ p)
    (F : (S → ℕ) → ℝ) (C : ℝ) (hfin : {n | F n ≠ C}.Finite) :
    ∑' n, p n * N.observableGenerator κ F n = 0 := by
  have hsupp : {n | F n - C ≠ 0}.Finite := by
    convert hfin using 1
    ext n; simp [sub_ne_zero]
  have h := tsum_mul_observableGenerator_eq_zero_of_finite_support N κ hb (fun n => F n - C) hsupp
  simpa [observableGenerator_sub_const] using h

end CRNT.Network.StationaryPermanence
