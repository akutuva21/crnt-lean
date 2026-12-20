import CRNT.Design.RobustnessTransfer

/-! # Localizing polynomial tests for unbounded count classes

Shift the test below zero on a larger box and extend it by zero. Incoming
jumps from beyond the larger box contribute with the favorable sign. The
only loss is proportional to volume times the probability outside the inner
box. No moment condition on the invariant count law is needed.
-/

noncomputable section
namespace CRNT.Dynamical
open Set Filter MvPolynomial Network Network.StationaryPermanence
variable {S : Type} [Fintype S] [DecidableEq S]

def band (S : Type) (a b : ℝ) : Set (Concentration S) :=
  Icc (fun _ => a) (fun _ => b)

instance (a b : ℝ) : CompactSpace (band S a b) := isCompact_iff_compactSpace.mp isCompact_Icc

private theorem generator_summable (N : Network S) (k : N.RateConstants)
    (π F : (S → ℕ) → ℝ) (hf : {n | F n ≠ 0}.Finite) :
    Summable (fun n => π n * N.observableGenerator k F n) := by
  classical
  let s := hf.toFinset
  refine summable_of_ne_finset_zero (s := s ∪ Finset.univ.biUnion
    (fun r => s.image fun m => N.predCount m r)) fun n hn => ?_
  have h0 : F n = 0 := by
    by_contra h
    exact hn (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
  suffices N.observableGenerator k F n = 0 by rw [this, mul_zero]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [h0, sub_zero]
  by_cases he : N.Enabled n r
  · have hnext : F (N.fireCount n r) = 0 := by
      by_contra h
      exact hn (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨r,hr,Finset.mem_image.mpr ⟨_,hf.mem_toFinset.mpr h,N.predCount_fireCount he⟩⟩))
    rw [hnext,mul_zero]
  · rw [N.stochasticMassActionRate_eq_zero_of_not_enabled k n r he,zero_mul]

variable {N : Network S} {k : N.RateConstants} {a b ε : ℝ} {h : Concentration S → ℝ}

private theorem cutoff (p : MvPolynomial S ℝ) (hb : 0 ≤ b) (N : Network S)
    (k : N.RateConstants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (V : ℝ) (hv : 0 < V), 1 ≤ V →
      ∃ F : (S → ℕ) → ℝ, {n | F n ≠ 0}.Finite ∧
        (∀ n, N.observableGenerator (N.volumeScale k V hv) F n ≤ V * C) ∧
        ∀ n, density V n ∈ band S a b →
          N.observableGenerator (N.volumeScale k V hv) F n =
          N.observableGenerator (N.volumeScale k V hv) (fun m => eval (density V m) p) n := by
  classical
  let R := b + ∑ r : N.R, ∑ i, ((N.reaction r).target i : ℝ)
  have hr : 0 ≤ R := by unfold R; positivity
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0 : Concentration S)) (b := fun _ => R)).exists_bound_of_continuousOn
    (MvPolynomial.continuous_eval p).continuousOn
  have hm : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl,fun _ => hr⟩)
  let L := fun r => k.k r * ((R + N.srcMol r + 1) ^ N.srcMol r) ^ Fintype.card S
  have hl : ∀ r, 0 ≤ L r := fun r => mul_nonneg (k.positive r).le (by positivity)
  refine ⟨∑ r, L r * (2*M), Finset.sum_nonneg fun r _ => mul_nonneg (hl r) (by positivity),
    fun V hv h1 => ?_⟩
  let good := fun n : S → ℕ => ∀ i, (n i : ℝ) ≤ R * V
  let F := fun n => if good n then eval (density V n) p - M else 0
  have hF : ∀ n, - (2*M) ≤ F n ∧ F n ≤ 0 := by
    intro n
    unfold F
    split_ifs with hn
    · have hi := hM (density V n) ⟨fun i => div_nonneg (Nat.cast_nonneg _) hv.le,
        fun i => (div_le_iff₀ hv).mpr (hn i)⟩
      rw [Real.norm_eq_abs,abs_le] at hi
      constructor <;> linarith
    · exact ⟨by linarith,le_rfl⟩
  refine ⟨F,?_,?_,?_⟩
  · refine (Fintype.piFinset fun _ : S => Finset.Iic ⌈R*V⌉₊).finite_toSet.subset ?_
    intro n hn
    have hg : good n := by
      by_contra h
      exact hn (ite_eq_right h)
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Iic.mpr
      (Nat.cast_le.mp ((hg i).trans (Nat.le_ceil _)))
  · intro n
    rw [Network.observableGenerator, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hnn := N.stochasticMassActionRate_nonneg (N.volumeScale k V hv) n r
    by_cases hg : good n
    · rw [← mul_assoc]
      refine (mul_le_mul_of_nonneg_left (show F (N.fireCount n r) - F n ≤ 2*M by
        linarith [(hF n).1,(hF (N.fireCount n r)).2]) hnn).trans ?_
      rw [N.stochasticRate_volumeScale k hv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (N.densRate_le k r h1 hr n hg) hv.le) (by positivity)
    · have hz : F n = 0 := ite_eq_right hg
      rw [hz, sub_zero]
      exact (mul_nonpos_of_nonneg_of_nonpos hnn (hF _).2).trans
        (mul_nonneg hv.le (mul_nonneg (hl r) (by positivity)))
  · intro n hn
    have hn' : ∀ i, (n i : ℝ) ≤ b*V := fun i => (div_le_iff₀ hv).mp (hn.2 i)
    have hg : good n := fun i => (hn' i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hv.le)
    refine Finset.sum_congr rfl fun r _ => ?_
    have hnext : good (N.fireCount n r) := by
      by_cases he : N.Enabled n r
      · intro i
        rw [N.fireCount_of_enabled he, Nat.cast_add, Nat.cast_sub (he i)]
        have ht : ((N.reaction r).target i : ℝ) ≤ R - b := by
          unfold R
          rw [add_sub_cancel_left]
          exact (Finset.single_le_sum (f := fun j => ((N.reaction r).target j : ℝ))
            (fun _ _ => by positivity) (Finset.mem_univ i)).trans
            (Finset.single_le_sum (f := fun q => ∑ j, ((N.reaction q).target j : ℝ))
              (fun _ _ => by positivity) (Finset.mem_univ r))
        nlinarith [hn' i, Nat.cast_nonneg (α := ℝ) ((N.reaction r).source i),
          Nat.cast_nonneg (α := ℝ) ((N.reaction r).target i)]
      · simpa [Network.fireCount,he] using hg
    simp only [F, ite_eq_left hg, ite_eq_left hnext, sub_sub_sub_cancel_right]

theorem Bound.localize (cert : Bound N k (band S a b) h ε) (hb : 0 ≤ b)
    (hε : 0 ≤ ε) {H : ℝ} (hh : ∀ x, |h x| ≤ H) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ (V : ℝ) (hv : 0 < V), 1 ≤ V →
      ∀ π, (∀ n, 0 ≤ π n) → HasSum π 1 → N.IsCMEStationary (N.volumeScale k V hv) π →
        -(ε + B / V + V * C * outsideMass π V a b) ≤ mean V π h := by
  classical
  obtain ⟨p,hp⟩ := cert
  obtain ⟨E,hE,he⟩ := generatorExpansion N k p
  obtain ⟨B,hB⟩ := ((isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace (band S a b))).prod
    (isCompact_Icc (a := (0:ℝ)) (b := 1))).exists_bound_of_continuousOn hE.continuousOn
  obtain ⟨C,hC,hcut⟩ := cutoff (a := a) p hb N k
  have hH := (abs_nonneg _).trans (hh 0)
  refine ⟨|B|,C+H,abs_nonneg _,by positivity,fun V hv h1 π hn ht hs => ?_⟩
  obtain ⟨F,hf,hg,heq⟩ := hcut V hv h1
  let bad := fun n : S → ℕ => ∃ i, (n i : ℝ) / V < a ∨ b < (n i : ℝ) / V
  let tail := fun n => if bad n then π n else 0
  have ht' : Summable tail := Summable.of_nonneg_of_le
    (fun n => by unfold tail; split <;> simp [hn]) (fun n => by unfold tail; split <;> simp [hn])
    ht.summable
  have hh' : Summable (fun n => π n * h (density V n)) := by
    refine Summable.of_norm_bounded (ht.summable.mul_right H) fun n => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hn n)]
    exact mul_le_mul_of_nonneg_left (hh _) (hn n)
  have hi : ∀ n, π n * N.observableGenerator (N.volumeScale k V hv) F n ≤
      π n * h (density V n) + π n * (ε + |B| / V) + tail n * (V * (C+H)) := by
    intro n
    by_cases hbad : bad n
    · simp only [tail, ite_eq_left hbad, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ (hn n)
      nlinarith [hg n,(abs_le.mp (hh (density V n))).1, div_nonneg (abs_nonneg B) hv.le]
    have hx : density V n ∈ band S a b :=
      ⟨fun i => le_of_not_gt fun hlt => hbad ⟨i,.inl hlt⟩,
       fun i => le_of_not_gt fun hlt => hbad ⟨i,.inr hlt⟩⟩
    have hi := hB (density V n,V⁻¹) ⟨hx,inv_nonneg.mpr hv.le, inv_le_one_of_one_le₀ h1⟩
    simp only [tail,ite_eq_right hbad,zero_mul,add_zero,← mul_add,heq n hx,he]
    apply mul_le_mul_of_nonneg_left _ (hn n)
    rw [← add_assoc,div_eq_inv_mul]
    exact add_le_add (hp _ hx) (mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans hi).trans (le_abs_self B)) (by positivity))
  have hu := (generator_summable N _ π F hf).tsum_le_tsum hi
    ((hh'.add (ht.summable.mul_right _)).add (ht'.mul_right _))
  rw [tsum_mul_observableGenerator_eq_zero_of_finite_support N _ hs F hf,
    (hh'.add (ht.summable.mul_right _)).tsum_add (ht'.mul_right _),
    hh'.tsum_add (ht.summable.mul_right _), ht.summable.tsum_mul_right,
    ht.tsum_eq, ht'.tsum_mul_right] at hu
  change 0 ≤ mean V π h + 1 * (ε + |B| / V) + outsideMass π V a b * (V * (C + H)) at hu
  linarith

end CRNT.Dynamical
