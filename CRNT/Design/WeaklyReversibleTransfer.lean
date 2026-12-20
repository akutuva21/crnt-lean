import CRNT.Design.StationaryLocalization
import CRNT.Stochastic.StationaryPermanence.GeneralStationary

/-! # Stationary transfer without conservation

For positively anchored classes of weakly reversible networks the exponential
permanence theorem absorbs the cost of the cutoff. The inner band is chosen
once, independently of the output, accuracy and test polynomials.
-/

noncomputable section
namespace CRNT.Dynamical
open Network Network.StationaryPermanence Filter
open scoped Topology
variable {S : Type} [Fintype S] [DecidableEq S]
  {N : Network S} {k : N.RateConstants} {o : ℝ → S → ℕ}

/-- Simultaneous existence, master equation and inverse-square tail bound. -/
structure Localized (N : Network S) (k : N.RateConstants) (o : ℝ → S → ℕ)
    (a b : ℝ) : Prop where
  positive : 0 < a
  ordered : a ≤ b
  laws : ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
    let law := InvariantOn N (N.volumeScale k V hv) (o V)
    (∃ π, law π) ∧ (∀ π, law π →
      N.IsCMEStationary (N.volumeScale k V hv) π ∧ V^2 * outsideMass π V a b ≤ 1)

theorem localize_wr [Nonempty S] (hwr : N.WeaklyReversible) (k : N.RateConstants)
    {x : Concentration S} (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) :
    ∃ a b, Localized N k o a b := by
  obtain ⟨a,b,c,ha,hab,hc,hl⟩ := general_stationary_permanence_network N hwr k o x hx ho
  obtain ⟨_,V₀,_,_,hu⟩ := exists_unique_stationary_of_resetRows N hwr k o x hx ho
    (resetRowsHypothesis_of_weaklyReversible N hwr k)
  have ht : Tendsto (fun V : ℝ => V^2 * Real.exp (-c * V)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc
  refine ⟨a,b,ha,hab,?_⟩
  filter_upwards [hl,eventually_ge_atTop V₀,ht.eventually (gt_mem_nhds zero_lt_one)]
    with V hV hge hex
  obtain ⟨hv,ex,tail⟩ := hV
  obtain ⟨π,_,hs,uniq,_⟩ := hu V hv hge
  refine ⟨hv,ex,fun p hp => ⟨by rwa [uniq p hp],?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (tail p hp) (sq_nonneg V)).trans (le_of_lt hex)

variable {a b H ε : ℝ} {h : Concentration S → ℝ}

theorem Localized.lower (l : Localized N k o a b) (cert : Bound N k (band S a b) h ε)
    (hε : 0 ≤ ε) (hh : ∀ x, |h x| ≤ H) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∀ (hv : 0 < V) π,
      InvariantOn N (N.volumeScale k V hv) (o V) π → -(ε + D / V) ≤ mean V π h := by
  obtain ⟨B,C,_,hc,hi⟩ := cert.localize (l.positive.le.trans l.ordered) hε hh
  refine ⟨B+C,?_⟩
  filter_upwards [l.laws,eventually_ge_atTop 1] with V hl h1 hv π hp
  obtain ⟨_,_,ht⟩ := hl
  obtain ⟨hs,htail⟩ := ht π hp
  refine le_trans (neg_le_neg ?_) (hi V hv h1 π hp.1 hp.2.1 hs)
  rw [add_div,← add_assoc]
  apply add_le_add_right
  rw [le_div_iff₀ hv]
  nlinarith [mul_le_mul_of_nonneg_left htail hc]

/-- At zero slack this gives a uniform O(1/V) stationary mean bound. -/
theorem Localized.rate (l : Localized N k o a b)
    (cert : Bound N k (band S a b) h ε ∧ Bound N k (band S a b) (-h) ε)
    (hε : 0 ≤ ε) (hh : ∀ x, |h x| ≤ H) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π → |mean V π h| ≤ ε + D / V := by
  obtain ⟨A,ha⟩ := l.lower cert.1 hε hh
  obtain ⟨B,hb⟩ := l.lower cert.2 hε (H := H) (fun x => by simpa using hh x)
  refine ⟨max A B,?_⟩
  filter_upwards [l.laws,ha,hb] with V hl hA hB
  obtain ⟨hv,ex,_⟩ := hl
  refine ⟨hv,ex,fun π hp => abs_le.mpr ⟨?_,?_⟩⟩
  · exact le_trans (neg_le_neg (by gcongr; exact le_max_left _ _)) (hA hv π hp)
  · have hi := hB hv π hp
    have he : mean V π (-h) = -mean V π h := by simp [mean, tsum_neg]
    rw [he,neg_le_neg_iff] at hi
    exact hi.trans (by gcongr; exact le_max_right _ _)

/-- All bounded continuous outputs with zero deterministic Liouville means on
the permanence band have vanishing stationary means on the anchored classes. -/
theorem weakly_reversible_transfer [Nonempty S] (hwr : N.WeaklyReversible)
    (k : N.RateConstants) {x : Concentration S} (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ ∀ h : Concentration S → ℝ, Continuous h →
      (∃ H, ∀ z, |h z| ≤ H) → Regulated N k (band S a b) h →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
        let law := InvariantOn N (N.volumeScale k V hv) (o V)
        (∃ π, law π) ∧ ∀ π, law π → |mean V π h| < ε := by
  obtain ⟨a,b,l⟩ := localize_wr hwr k hx ho
  refine ⟨a,b,l.positive,l.ordered,?_⟩
  rintro f hf ⟨M,hM⟩ hr δ hδ
  obtain ⟨D,hd⟩ := l.rate ((complete _ _ _ hf).mp hr _ (half_pos hδ)) (half_pos hδ).le hM
  have ht : Tendsto (fun V : ℝ => D / V) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hd,ht.eventually (gt_mem_nhds (half_pos hδ))] with V hV he
  obtain ⟨hv,ex,hi⟩ := hV
  exact ⟨hv,ex,fun π hp => (hi π hp).trans_lt (by change D / V < δ/2 at he; linarith)⟩

end CRNT.Dynamical

namespace CRNT.Dynamical
open Network Network.StationaryPermanence Filter
variable {S : Type} [Fintype S] [DecidableEq S] {N : Network S} {k : N.RateConstants}
  {o : ℝ → S → ℕ} {a b : ℝ}

/-- A polynomial Lyapunov inequality on the permanence band forces
concentration of a possibly unbounded output. The loss is capped before
integration, so no moment assumption on the output is hidden here. -/
theorem Localized.concentration (l : Localized N k o a b) (g : Concentration S → ℝ)
    (p : MvPolynomial S ℝ) (hp : ∀ x ∈ band S a b, drift N k p x ≤ -(g x)^2) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π → ∀ δ : ℝ, 0 < δ →
        (∑' n, if δ ≤ |g (density V n)| then π n else 0) ≤
          (D / V) / min 1 (δ^2) := by
  let loss := fun x => min 1 ((g x)^2)
  have h0 : ∀ x, 0 ≤ loss x := fun x => le_min zero_le_one (sq_nonneg _)
  have h1 : ∀ x, |loss x| ≤ 1 := fun x => by rw [abs_of_nonneg (h0 x)]; exact min_le_left _ _
  have cert : Bound N k (band S a b) loss 0 ∧ Bound N k (band S a b) (-loss) 0 := by
    constructor
    · exact ⟨0,fun x _ => by simpa [drift,slope] using h0 x⟩
    · refine ⟨p,fun x hx => ?_⟩
      rw [Pi.neg_apply,add_zero]
      exact (hp x hx).trans (neg_le_neg (min_le_right _ _))
  obtain ⟨D,hD⟩ := l.rate cert le_rfl h1
  refine ⟨D,?_⟩
  filter_upwards [hD] with V hV
  obtain ⟨hv,ex,he⟩ := hV
  refine ⟨hv,ex,fun π hπ δ hδ => ?_⟩
  have ht := hπ.2.1.summable
  let tail := fun n => if δ ≤ |g (density V n)| then π n else 0
  have hs : Summable tail := Summable.of_nonneg_of_le
    (fun n => by unfold tail; split <;> simp [hπ.1])
    (fun n => by unfold tail; split <;> simp [hπ.1]) ht
  have hl : Summable (fun n => π n * loss (density V n)) := Summable.of_nonneg_of_le
    (fun n => mul_nonneg (hπ.1 n) (h0 _))
    (fun n => mul_le_of_le_one_right (hπ.1 n) (min_le_left _ _)) ht
  rw [le_div_iff₀ (by positivity),← hs.tsum_mul_right]
  have hh := he π hπ
  rw [zero_add] at hh
  refine le_trans ((hs.mul_right _).tsum_le_tsum ?_ hl) ((le_abs_self _).trans hh)
  intro n
  unfold tail
  split_ifs with hh'
  · apply mul_le_mul_of_nonneg_left _ (hπ.1 n)
    apply min_le_min le_rfl
    simpa using pow_le_pow_left₀ hδ.le hh' 2
  · rw [zero_mul]
    exact mul_nonneg (hπ.1 n) (h0 _)

end CRNT.Dynamical
