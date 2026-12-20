import CRNT.Design.DeterministicTransfer

/-! # Transfer for unbounded outputs

The count-level bound beyond M V beats any fixed exponential growth in
density at large volume. This yields absolute summability and makes the
error from clipping the observable negligible uniformly over stationary laws.
-/

noncomputable section
namespace CRNT.Dynamical
open Network Network.StationaryPermanence Set Filter MvPolynomial
open scoped Topology
variable {S : Type} [Fintype S]

def ExponentialGrowth (h : Concentration S → ℝ) : Prop :=
  ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x : Concentration S, (∀ i, 0 ≤ x i) →
    |h x| ≤ A * Real.exp (B * ∑ i, x i)

theorem polynomial_growth (p : MvPolynomial S ℝ) :
    ExponentialGrowth (fun x => eval x p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨|a|,0,abs_nonneg _,le_rfl,by simp⟩
  | add p q hp hq =>
    obtain ⟨A,B,ha,hb,hp⟩ := hp
    obtain ⟨C,D,hc,hd,hq⟩ := hq
    refine ⟨A+C,B+D,by positivity,by positivity,fun x hx => ?_⟩
    have hi := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hx i)
    dsimp only
    rw [map_add,add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((hp x hx).trans ?_) ((hq x hx).trans ?_))
    · gcongr; linarith
    · gcongr; linarith
  | mul_X p i hp =>
    obtain ⟨A,B,ha,hb,hp⟩ := hp
    refine ⟨A,B+1,ha,by positivity,fun x hx => ?_⟩
    have hi : x i ≤ Real.exp (∑ j, x j) := by
      linarith [Finset.single_le_sum (f := x) (fun j _ => hx j) (Finset.mem_univ i),
        Real.add_one_le_exp (∑ j, x j)]
    dsimp only
    rw [map_mul,eval_X,abs_mul,abs_of_nonneg (hx i),add_mul,one_mul,Real.exp_add,← mul_assoc]
    exact mul_le_mul (hp x hx) hi (hx i) (by positivity)

private theorem summable_weight [DecidableEq S] :
    Summable (fun n : S → ℕ => Real.exp (-(totalMass n : ℝ)/4)) := by
  let f := fun j : ℕ => Real.exp ((j : ℝ)*(-1/4))
  have hs : Summable f := Real.summable_exp_nat_mul_iff.mpr (by norm_num)
  have hn : ∀ j, 0 ≤ f j := fun _ => (Real.exp_pos _).le
  have he : ∀ n : S → ℕ, Real.exp (-(totalMass n : ℝ)/4) = ∏ i, f (n i) := by
    intro n
    unfold f totalMass
    rw [← Real.exp_sum,← Finset.sum_mul,Nat.cast_sum]
    congr 1; ring
  simp_rw [he]
  refine summable_of_sum_le (c := (∑' j, f j)^Fintype.card S)
    (fun n => Finset.prod_nonneg fun _ _ => hn _) (fun F => ?_)
  let M := F.sup totalMass
  have hsub : F ⊆ Fintype.piFinset fun _ : S => Finset.Iic M := by
    intro n h
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Iic.mpr
      ((Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := totalMass) h))
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => Finset.prod_nonneg fun _ _ => hn _)).trans ?_
  rw [← Finset.prod_univ_sum,Finset.prod_const,Finset.card_univ]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => hn _)
    (hs.sum_le_tsum _ fun _ _ => hn _) _

variable [DecidableEq S] [Nonempty S] {N : Network S} {k : N.RateConstants}
  {h : Concentration S → ℝ} {o : ℝ → S → ℕ} {x : Concentration S}

/-- An exact pair of tests gives an inverse-volume bound even for
unbounded outputs. Positive slack is retained in the estimate. -/
theorem rate_growth (hw : N.WeaklyReversible) (hc : Continuous h) (hg : ExponentialGrowth h)
    (hx : x.Positive) (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i)))
    {ε : ℝ} (he : 0 ≤ ε)
    (certs : ∀ a b : ℝ, 0 < a → a ≤ b →
      Bound N k (band S a b) h ε ∧ Bound N k (band S a b) (-h) ε) :
    ∃ D : ℝ, ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π →
        Summable (fun n => π n * h (density V n)) ∧ |mean V π h| ≤ ε + D/V := by
  obtain ⟨A,B,hA,hB,hg⟩ := hg
  obtain ⟨a,b,l⟩ := localize_wr hw k hx ho
  obtain ⟨M,V₀,hm,_,htail⟩ := level_bound_of_resetRows N hw k
    (resetRowsHypothesis_of_weaklyReversible N hw k) o x hx ho
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := (0 : Concentration S)) (b := fun _ => max b M)).exists_bound_of_continuousOn
    hc.continuousOn
  let g := fun z => max (-|R|) (min |R| (h z))
  have gb : ∀ z, |g z| ≤ |R| := fun z => abs_le.mpr
    ⟨le_max_left _ _,max_le (neg_le_self (abs_nonneg _)) (min_le_left _ _)⟩
  have ge : ∀ z ∈ Icc (0 : Concentration S) (fun _ => max b M), g z = h z := by
    intro z hz
    have hi : |h z| ≤ |R| := (hR z hz).trans (le_abs_self R)
    exact (congrArg (max (-|R|)) (min_eq_right (abs_le.mp hi).2)).trans
      (max_eq_right (abs_le.mp hi).1)
  have eqband : ∀ z ∈ band S a b, g z = h z := fun z hz =>
    ge z ⟨fun i => l.positive.le.trans (hz.1 i),fun i => (hz.2 i).trans (le_max_left _ _)⟩
  have hc' := certs a b l.positive l.ordered
  have cert : Bound N k (band S a b) g ε ∧ Bound N k (band S a b) (-g) ε := by
    obtain ⟨⟨p,hp⟩,⟨q,hq⟩⟩ := hc'
    exact ⟨⟨p,fun z hz => by rw [eqband z hz]; exact hp z hz⟩,
      ⟨q,fun z hz => by rw [Pi.neg_apply,eqband z hz]; exact hq z hz⟩⟩
  obtain ⟨D,hd⟩ := l.rate cert he gb
  let W := fun n : S → ℕ => (4*(A+|R|)) * Real.exp (-(totalMass n : ℝ)/4)
  have sw : Summable W := summable_weight.mul_left _
  refine ⟨D + ∑' n, W n,?_⟩
  filter_upwards [l.laws,hd,eventually_ge_atTop V₀,eventually_ge_atTop (2*B)]
    with V hl hvd hV₀ hVB
  obtain ⟨hv,ex,hs⟩ := hl
  obtain ⟨_,_,hd'⟩ := hvd
  refine ⟨hv,ex,fun π hπ => ?_⟩
  have hp := htail V hv hV₀ 0 le_rfl zero_le_one π hπ.2.1 hπ.2.2.1
    ((isDiscountedBalanced_zero_iff _ _ _ _).mpr ⟨hπ.1,(hs π hπ).1⟩)
  let f := fun n => π n * h (density V n)
  let u := fun n => π n * g (density V n)
  have hu : Summable u := by
    refine Summable.of_norm_bounded (hπ.2.1.summable.mul_right |R|) fun n => ?_
    unfold u
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hπ.1 n)]
    exact mul_le_mul_of_nonneg_left (gb _) (hπ.1 n)
  have hfu : ∀ n, ‖f n - u n‖ ≤ W n / V := by
    intro n
    have hn : ∀ i, 0 ≤ density V n i := fun i => div_nonneg (Nat.cast_nonneg _) hv.le
    have hmass : (∑ i, density V n i) = (totalMass n : ℝ)/V := by
      simp [density,totalMass,Finset.sum_div]
    unfold f u
    by_cases hn' : M * V ≤ (totalMass n : ℝ)
    · have hlarge : V ≤ (totalMass n : ℝ) := by nlinarith
      have hb' : B * (∑ i, density V n i) ≤ (totalMass n : ℝ)/2 := by
        rw [hmass,← mul_div_assoc,div_le_iff₀ hv]
        nlinarith [Nat.cast_nonneg (α := ℝ) (totalMass n)]
      have hnn : 1 ≤ Real.exp ((totalMass n : ℝ)/2) := Real.one_le_exp_iff.mpr (by positivity)
      have hj : |h (density V n) - g (density V n)| ≤ (A+|R|) * Real.exp ((totalMass n : ℝ)/2) := by
        rw [add_mul]
        exact (abs_sub _ _).trans (add_le_add ((hg _ hn).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb') hA))
          ((gb _).trans (le_mul_of_one_le_right (abs_nonneg _) hnn)))
      rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (hπ.1 n)]
      refine (mul_le_mul (hp n hn') hj (abs_nonneg _) (Real.exp_pos _).le).trans ?_
      let m := (totalMass n : ℝ)
      have hv' : V ≤ 4 * Real.exp (m/4) := by
        change V ≤ m at hlarge
        linarith [Real.add_one_le_exp (m/4)]
      rw [le_div_iff₀ hv]
      refine (mul_le_mul_of_nonneg_left hv' (by positivity)).trans_eq ?_
      change Real.exp (-m) * ((A+|R|) * Real.exp (m/2)) * (4 * Real.exp (m/4)) =
        4*(A+|R|)* Real.exp (-m/4)
      rw [show -m / 4 = -m + m/2 + m/4 by ring, Real.exp_add, Real.exp_add]
      ring
    · have hb' : density V n ∈ Icc (0 : Concentration S) (fun _ => max b M) := by
        refine ⟨hn,fun i => le_trans ?_ (le_max_right _ _)⟩
        have hi := Finset.single_le_sum (f := density V n) (fun j _ => hn j) (Finset.mem_univ i)
        rw [hmass] at hi
        exact hi.trans ((div_le_iff₀ hv).mpr (le_of_not_ge hn'))
      rw [ge _ hb',sub_self,norm_zero]
      unfold W
      positivity
  have hs' := sw.div_const V
  have hdif : Summable (fun n => f n - u n) := Summable.of_norm_bounded hs' hfu
  have hf : Summable f := by simpa using hdif.add hu
  refine ⟨hf,?_⟩
  have hi := (norm_tsum_le_tsum_norm hdif.norm).trans (hdif.norm.tsum_le_tsum hfu hs')
  rw [hf.tsum_sub hu,Real.norm_eq_abs] at hi
  rw [tsum_div_const] at hi
  change |mean V π h - mean V π g| ≤ (∑' n, W n)/V at hi
  have hj := abs_sub_le (mean V π h) (mean V π g) 0
  simp only [sub_zero] at hj
  rw [add_div]
  linarith [hd' π hπ]

/-- Deterministic pointwise time regulation implies convergence of the
untruncated stationary mean, including every polynomial observable. -/
theorem TimeRegulated.transfer_growth (hr : TimeRegulated N k h) (hw : N.WeaklyReversible)
    (hc : Continuous h) (hg : ExponentialGrowth h) (hx : x.Positive)
    (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i))) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π →
        Summable (fun n => π n * h (density V n)) ∧ |mean V π h| < ε := by
  have hcert : ∀ a b : ℝ, 0 < a → a ≤ b →
      Bound N k (band S a b) h (ε/2) ∧ Bound N k (band S a b) (-h) (ε/2) :=
    fun a b ha _ => (complete N k (band S a b) hc).mp
      (hr.regulated hw hc (fun z hz i => ha.trans_le (hz.1 i))) _ (half_pos he)
  obtain ⟨D,hd⟩ := rate_growth hw hc hg hx ho (half_pos he).le hcert
  have hD : Tendsto (fun V : ℝ => D/V) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hd,hD.eventually (gt_mem_nhds (half_pos he))] with V hV hD'
  obtain ⟨hv,ex,hi⟩ := hV
  change D/V < ε/2 at hD'
  exact ⟨hv,ex,fun π hπ => ⟨(hi π hπ).1,(hi π hπ).2.trans_lt (by linarith)⟩⟩

/-- Direct setpoint formulation. The mean is taken on the original output,
and absolute convergence is part of the conclusion. -/
theorem polynomial_setpoint (p : MvPolynomial S ℝ) (c : ℝ)
    (hr : TimeRegulated N k (fun z => eval z p - c)) (hw : N.WeaklyReversible)
    (hx : x.Positive) (ho : ∀ i, Tendsto (fun V => (o V i : ℝ) / V) atTop (𝓝 (x i)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ V : ℝ in atTop, ∃ hv : 0 < V,
      let law := InvariantOn N (N.volumeScale k V hv) (o V)
      (∃ π, law π) ∧ ∀ π, law π →
        Summable (fun n => π n * eval (density V n) p) ∧
        |mean V π (fun z => eval z p) - c| < ε := by
  have hg : ExponentialGrowth (fun z => eval z p - c) := by
    convert polynomial_growth (p - C c) using 1
    funext z
    simp
  filter_upwards [hr.transfer_growth hw ((MvPolynomial.continuous_eval p).sub continuous_const)
    hg hx ho he] with V hV
  obtain ⟨hv,ex,hi⟩ := hV
  refine ⟨hv,ex,fun π hπ => ?_⟩
  obtain ⟨hs,hb⟩ := hi π hπ
  have hu := hπ.2.1.summable.mul_right c
  have hf : Summable (fun n => π n * eval (density V n) p) := by
    simpa only [Pi.add_apply,mul_sub,sub_add_cancel] using hs.add hu
  refine ⟨hf,?_⟩
  unfold mean at *
  simp only [mul_sub,hf.tsum_sub hu,hπ.2.1.summable.tsum_mul_right,hπ.2.1.tsum_eq,one_mul] at hb
  exact hb

end CRNT.Dynamical
