import CRNT.Design.RatioClosure

/-!
# Two applications of complex ratio closure

Mokhtar, Sridharan & Araujo, bioRxiv 10.64898/2026.12.17.774977, Remark 3.5 and
Figure 4. Reaction indices are zero-based. All reference fluxes are actual
mass-action rates, and each reduced balance system is checked against the ODE.
-/

namespace CRNT.Examples.RatioClosure

open CRNT.RatioClosure

noncomputable section

variable {S J R : Type} [Fintype S] [DecidableEq S] [Fintype R] [DecidableEq R]

/-- Column labels can be shared by reactions with the same source. -/
def network (y : J → Complex S) (src : R → J) (dst : R → Complex S) : Network S :=
  ⟨R, inferInstance, inferInstance, fun r => ⟨y (src r), dst r⟩⟩

def balance (y : J → Complex S) (src : R → J) (dst : R → Complex S) (u : R → ℝ) :=
  ∀ s, ∑ r, u r * ((dst r s : ℝ) - (y (src r) s : ℝ)) = 0

def kernel (src : R → J) (B : (R → ℝ) → Prop) (u : R → ℝ) : Set (J → ℝ) :=
  {v | B (fun r => u r * v (src r))}

theorem present (y : J → Complex S) (src : R → J) (dst : R → Complex S)
    (B : (R → ℝ) → Prop) (hb : ∀ u, balance y src dst u ↔ B u)
    (κ : (network y src dst).RateConstants) {x₀ : Concentration S} (hx : x₀.Positive)
    (hs : (network y src dst).IsMassActionSteadyState κ x₀) :
    Presents y (kernel src B (fun r => (network y src dst).massActionRate κ r x₀))
      (network y src dst) κ x₀ := by
  refine ⟨hx, hs, fun x _ => ?_⟩
  let N := network y src dst
  change balance y src dst (fun r => N.massActionRate κ r x) ↔ B _
  rw [hb]
  apply iff_of_eq
  apply congrArg B
  funext r
  change κ.k r * (y (src r)).massActionMonomial x =
    κ.k r * (y (src r)).massActionMonomial x₀ * activity y x₀ x (src r)
  rw [mul_assoc, activity, mul_div_cancel₀ _ (Complex.massActionMonomial_pos hx _).ne']

namespace Remark35

def y : Fin 4 → Complex (Fin 2) := ![![0,0], ![1,0], ![0,1], ![1,1]]
def dst : Fin 4 → Complex (Fin 2) := ![y 3, y 0, y 0, y 1]
def N := network y id dst

def B (u : Fin 4 → ℝ) := u 0 = u 1 ∧ u 0 = u 2 + u 3

theorem balances (u : Fin 4 → ℝ) : balance y id dst u ↔ B u := by
  simp [balance, Fin.forall_fin_two, Fin.sum_univ_succ, y, dst, B]
  constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith

/-- Both species are pinned. The second round uses A+B − B = A − 0. -/
theorem robust (κ : N.RateConstants) {x₀ : Concentration (Fin 2)} (hx : x₀.Positive)
    (hs : N.IsMassActionSteadyState κ x₀) :
    N.HasACRAt κ 0 ∧ N.HasACRAt κ 1 ∧ N.HasToricSteadyStates κ := by
  let u := fun r : Fin 4 => N.massActionRate κ r x₀
  let K := kernel id B u
  have P : Presents y K N κ x₀ := present y id dst B balances κ hx hs
  have hu : B u := (balances u).mp hs
  have hp (r : Fin 4) : 0 < u r := N.massActionRate_pos κ r hx
  have first (v) (hv : v ∈ K) : v 0 = v 1 := by
    have h : u 0 * v 0 = u 1 * v 1 := hv.1
    rw [hu.1] at h
    exact mul_left_cancel₀ (hp 1).ne' h
  have hA : gap y 1 0 ∈ stage y K 1 := infer_gap y K (fun v hv _ => (first v hv).symm)
  have shift : gap y 2 3 = gap y 0 1 := by
    funext s
    fin_cases s <;> norm_num [gap, y]
  have hB : gap y 2 0 ∈ stage y K 2 := by
    apply collapse y K first shift
    intro v hv he
    have h : u 0 * v 0 = u 2 * v 2 + u 3 * v 3 := hv.2
    rw [← he, ← add_mul, ← hu.2] at h
    exact mul_left_cancel₀ (hp 0).ne' h.symm
  have a : gap y 1 0 = Pi.single 0 1 := by
    funext s
    fin_cases s <;> norm_num [gap, y, Pi.single_apply]
  have b : gap y 2 0 = Pi.single 1 1 := by
    funext s
    fin_cases s <;> norm_num [gap, y, Pi.single_apply]
  refine ⟨P.acr (a ▸ hA : Pi.single 0 1 ∈ stage y K 1),
    P.acr (b ▸ hB : Pi.single 1 1 ∈ stage y K 2), P.toric (n := 2) ?_⟩
  intro v he
  have hv := he 1 0 (stage_mono y K (by decide : 1 ≤ 2) hA)
  have hw := he 2 0 hB
  have hz := he 2 3 (shift.symm ▸ stage_mono y K (by decide : 1 ≤ 2)
    (infer_gap y K (fun v hv _ => first v hv) : gap y 0 1 ∈ stage y K 1))
  change u 0 * v 0 = u 1 * v 1 ∧ u 0 * v 0 = u 2 * v 2 + u 3 * v 3
  rw [hv, ← hz, hw, ← add_mul, ← hu.2, hu.1]
  exact ⟨rfl, rfl⟩

/-- The positive reference need not be supplied for this network. -/
theorem exists_positive (κ : N.RateConstants) :
    ∃ x : Concentration (Fin 2), x.Positive ∧ N.IsMassActionSteadyState κ x := by
  let k : Fin 4 → ℝ := κ.k
  have hp (r : Fin 4) : 0 < k r := κ.positive r
  let a := k 0 / k 1
  let b := k 0 / (k 2 + k 3 * a)
  have ha := div_pos (hp 0) (hp 1)
  have hd := add_pos (hp 2) (mul_pos (hp 3) ha)
  have hb := div_pos (hp 0) hd
  refine ⟨![a,b], ?_, ?_⟩
  · intro s
    fin_cases s
    exact ha
    exact hb
  apply (balances (fun r => N.massActionRate κ r ![a,b])).mpr
  change B (fun r => k r * (y r).massActionMonomial ![a,b])
  simp [B, y, Complex.massActionMonomial, Fin.prod_univ_two]
  constructor
  · exact (mul_div_cancel₀ _ (hp 1).ne').symm
  · have he : (k 2 + k 3 * a) * b = k 0 := mul_div_cancel₀ _ hd.ne'
    linarith

theorem standard (s : Fin 2) : N.HasStandardACR s := by
  intro κ
  obtain ⟨_, hx, hs⟩ := exists_positive κ
  obtain ⟨ha,hb,_⟩ := robust κ hx hs
  fin_cases s
  exact ha
  exact hb

end Remark35

namespace EnvZ

/-- Species in order XD, X, XT, Xp, Y, Yp, XpY, XTYp, XDYp. -/
def atom (i : Fin 9) : Complex (Fin 9) := Pi.single i 1

/-- Reactant complexes XD, X, XT, Xp+Y, XpY, XT+Yp, XTYp, XD+Yp, XDYp. -/
def y : Fin 9 → Complex (Fin 9) :=
  ![atom 0, atom 1, atom 2, atom 3 + atom 4, atom 6,
    atom 2 + atom 5, atom 7, atom 0 + atom 5, atom 8]

def src : Fin 14 → Fin 9 := ![0,1,1,2,2,3,4,4,5,6,6,7,8,8]
def dst : Fin 14 → Complex (Fin 9) :=
  ![y 1, y 0, y 2, y 1, atom 3, y 4, y 3, atom 1 + atom 5,
    y 6, y 5, atom 2 + atom 4, y 8, y 7, atom 0 + atom 4]
def N := network y src dst

def B (u : Fin 14 → ℝ) :=
  u 0 = u 1 ∧ u 2 = u 3 + u 4 ∧ u 4 = u 7 ∧ u 5 = u 6 + u 7 ∧
  u 8 = u 9 + u 10 ∧ u 11 = u 12 + u 13 ∧ u 7 = u 10 + u 13

set_option maxHeartbeats 1600000 in
theorem balances (u : Fin 14 → ℝ) : balance y src dst u ↔ B u := by
  simp [balance, Fin.forall_fin_succ, Fin.sum_univ_succ, src, dst, y, atom, Pi.single_apply, B]
  constructor <;> intro h <;> split_ands <;> linarith

variable {u : Fin 14 → ℝ}

/-- The three series classes. The last balance still couples the classes. -/
theorem series (hu : B u) (hp : ∀ r, 0 < u r) (v : Fin 9 → ℝ)
    (hv : v ∈ kernel src B u) :
    v 0 = v 1 ∧ v 1 = v 2 ∧ v 2 = v 4 ∧ v 3 = v 4 ∧ v 5 = v 6 ∧ v 7 = v 8 := by
  change u 0 * v 0 = u 1 * v 1 ∧ u 2 * v 1 = u 3 * v 2 + u 4 * v 2 ∧
    u 4 * v 2 = u 7 * v 4 ∧ u 5 * v 3 = u 6 * v 4 + u 7 * v 4 ∧
    u 8 * v 5 = u 9 * v 6 + u 10 * v 6 ∧ u 11 * v 7 = u 12 * v 8 + u 13 * v 8 ∧
    u 7 * v 4 = u 10 * v 6 + u 13 * v 8 at hv
  obtain ⟨a,b,c,d,e,f,_⟩ := hv
  obtain ⟨a',b',c',d',e',f',_⟩ := hu
  rw [← a'] at a
  rw [← add_mul, ← b'] at b
  rw [← c'] at c
  rw [← add_mul, ← d'] at d
  rw [← add_mul, ← e'] at e
  rw [← add_mul, ← f'] at f
  exact ⟨mul_left_cancel₀ (hp 0).ne' a, mul_left_cancel₀ (hp 2).ne' b,
    mul_left_cancel₀ (hp 4).ne' c, mul_left_cancel₀ (hp 5).ne' d,
    mul_left_cancel₀ (hp 8).ne' e, mul_left_cancel₀ (hp 11).ne' f⟩

theorem yp_gap (hu : B u) (hp : ∀ r, 0 < u r) :
    gap y 7 0 ∈ stage y (kernel src B u) 2 := by
  apply collapse y _ (a := 0) (b := 2) (j := 5)
  · intro v hv
    obtain ⟨a,b,_⟩ := series hu hp v hv
    exact a.trans b
  · funext s
    simp [gap, y]
  · intro v hv he
    obtain ⟨a,b,c,_,e,f⟩ := series hu hp v hv
    have h : u 7 * v 4 = u 10 * v 6 + u 13 * v 8 := hv.2.2.2.2.2.2
    rw [← e, ← f, ← he, ← add_mul, ← hu.2.2.2.2.2.2] at h
    exact (mul_left_cancel₀ (hp 7).ne' h.symm).trans (a.trans (b.trans c)).symm

set_option maxHeartbeats 800000 in
/-- The second round is essential. A signed kernel vector separates the two
phosphatase classes from the first class. Its zero/nonzero indicator is the
label induced by w on the nine reactants. -/
theorem yp_not_first (hu : B u) (hp : ∀ r, 0 < u r) :
    Pi.single 5 (1 : ℝ) ∉ stage y (kernel src B u) 1 := by
  let v : Fin 9 → ℝ := ![0,0,0,0,0,u 13,u 13,-u 10,-u 10]
  let w : Fin 9 → ℝ := ![0,0,0,0,0,1,0,1,1]
  have hv : v ∈ kernel src B u := by
    obtain ⟨_,_,_,_,a,b,_⟩ := hu
    change B (fun r => u r * v (src r))
    simp [B, v, src, a, b]
    ring_nf
    simp
  have inj : ∀ i j, y i = y j → i = j := by decide
  have hw : w ∈ orthSum (stage y (kernel src B u) 1) := by
    apply separate_first y _ inj v hv w (fun z => if z = 0 then 0 else 1)
    intro i
    fin_cases i <;> norm_num [w, y, v, atom, Pi.single_apply, Fin.sum_univ_succ,
      (hp 13).ne', (hp 10).ne']
  intro h
  have he := mem_orthSum.mp hw _ h
  simp [Pi.single_apply, w] at he

/-- Figure 4, at any positive reference steady state. -/
theorem robust (κ : N.RateConstants) {x₀ : Concentration (Fin 9)} (hx : x₀.Positive)
    (hs : N.IsMassActionSteadyState κ x₀) :
    N.HasACRAt κ 5 ∧ N.HasToricSteadyStates κ ∧
    ∀ x : Concentration (Fin 9), x.Positive → N.IsMassActionSteadyState κ x →
      x 0 / x 2 = x₀ 0 / x₀ 2 := by
  let u := fun r : Fin 14 => N.massActionRate κ r x₀
  let K := kernel src B u
  have P : Presents y K N κ x₀ := present y src dst B balances κ hx hs
  have hu : B u := (balances u).mp hs
  have hp (r : Fin 14) : 0 < u r := N.massActionRate_pos κ r hx
  have h := yp_gap hu hp
  have eq : gap y 7 0 = Pi.single 5 1 := by
    funext s
    simp [gap, y, atom, Pi.single_apply]
  have pair : gap y 0 2 ∈ stage y K 1 := by
    apply infer_gap
    intro v hv _
    obtain ⟨a,b,_⟩ := series hu hp v hv
    exact a.trans b
  have diff : gap y 0 2 = Pi.single 0 1 - Pi.single 2 1 := by
    funext s
    simp [gap, y, atom, Pi.single_apply]
  refine ⟨P.acr (eq ▸ h : Pi.single 5 1 ∈ stage y K 2), P.toric (n := 2) ?_,
    fun _ => P.crr (diff ▸ pair : Pi.single 0 1 - Pi.single 2 1 ∈ stage y K 1)⟩
  intro v he
  have lock (i j : Fin 9) (hh : ∀ w ∈ K, w i = w j) : v i = v j :=
    he _ _ (stage_mono y K (by decide : 1 ≤ 2)
      (infer_gap y K (fun w hw _ => hh w hw) : gap y i j ∈ stage y K 1))
  have a := lock 0 1 (fun w hw => (series hu hp w hw).1)
  have b := lock 1 2 (fun w hw => (series hu hp w hw).2.1)
  have c := lock 2 4 (fun w hw => (series hu hp w hw).2.2.1)
  have d := lock 3 4 (fun w hw => (series hu hp w hw).2.2.2.1)
  have e := lock 5 6 (fun w hw => (series hu hp w hw).2.2.2.2.1)
  have f := lock 7 8 (fun w hw => (series hu hp w hw).2.2.2.2.2)
  have g := he _ _ h
  have shift : gap y 7 5 = gap y 0 2 := by funext s; simp [gap, y]
  have q := he 7 5 (by rw [shift]; exact stage_mono y K (by decide : 1 ≤ 2) pair)
  have const : ∀ i, v i = v 4 := by
    intro i
    fin_cases i <;> simp [← e, ← f, ← q, g, a, b, c, d]
  change B (fun r => u r * v (src r))
  obtain ⟨ha,hb,hc,hd,he',hf,hg⟩ := hu
  rw [hc] at hb
  simp [B, const, ← add_mul, ← ha, ← hb, ← hd, ← he', ← hf, ← hg, hc]

private theorem mono_atom (x : Concentration (Fin 9)) (i : Fin 9) :
    (atom i).massActionMonomial x = x i := by
  simp [Complex.massActionMonomial, atom, Pi.single_apply]

private theorem mono_pair (x : Concentration (Fin 9)) (i j : Fin 9) :
    Complex.massActionMonomial (atom i + atom j) x = x i * x j := by
  simp only [Complex.massActionMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  exact congrArg₂ (· * ·) (mono_atom x i) (mono_atom x j)

/-- Choose X = Y = 1. Solve the linear balances first, then the Yp balance
with both phosphatase terms. No compatibility class is prescribed. -/
theorem exists_positive (κ : N.RateConstants) :
    ∃ x : Concentration (Fin 9), x.Positive ∧ N.IsMassActionSteadyState κ x := by
  let k : Fin 14 → ℝ := κ.k
  have hp (i : Fin 14) : 0 < k i := κ.positive i
  let d := k 1 / k 0
  let t := k 2 / (k 3 + k 4)
  let p := k 4 * t / k 7
  let xp := (k 6 + k 7) * p / k 5
  let gt := k 8 * t / (k 9 + k 10)
  let gd := k 11 * d / (k 12 + k 13)
  let yp := k 7 * p / (k 10 * gt + k 13 * gd)
  have hd : 0 < d := div_pos (hp 1) (hp 0)
  have ht : 0 < t := div_pos (hp 2) (add_pos (hp 3) (hp 4))
  have hp' : 0 < p := div_pos (mul_pos (hp 4) ht) (hp 7)
  have hxp : 0 < xp := div_pos (mul_pos (add_pos (hp 6) (hp 7)) hp') (hp 5)
  have hgt : 0 < gt := div_pos (mul_pos (hp 8) ht) (add_pos (hp 9) (hp 10))
  have hgd : 0 < gd := div_pos (mul_pos (hp 11) hd) (add_pos (hp 12) (hp 13))
  have hden := add_pos (mul_pos (hp 10) hgt) (mul_pos (hp 13) hgd)
  have hyp : 0 < yp := div_pos (mul_pos (hp 7) hp') hden
  let x : Concentration (Fin 9) := ![d,1,t,xp,1,yp,p,gt * yp,gd * yp]
  refine ⟨x, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [x, hd, ht, hp', hxp, hyp, mul_pos hgt hyp, mul_pos hgd hyp]
  apply (balances (fun r => N.massActionRate κ r x)).mpr
  change B (fun r => k r * (y (src r)).massActionMonomial x)
  simp [B, src, y, mono_pair, mono_atom, x]
  have a : k 0 * d = k 1 := mul_div_cancel₀ _ (hp 0).ne'
  have b : (k 3 + k 4) * t = k 2 := mul_div_cancel₀ _ (add_pos (hp 3) (hp 4)).ne'
  have c : k 7 * p = k 4 * t := mul_div_cancel₀ _ (hp 7).ne'
  have e : k 5 * xp = (k 6 + k 7) * p := mul_div_cancel₀ _ (hp 5).ne'
  have f : (k 9 + k 10) * gt = k 8 * t := mul_div_cancel₀ _ (add_pos (hp 9) (hp 10)).ne'
  have g : (k 12 + k 13) * gd = k 11 * d := mul_div_cancel₀ _ (add_pos (hp 12) (hp 13)).ne'
  have h : (k 10 * gt + k 13 * gd) * yp = k 7 * p := mul_div_cancel₀ _ hden.ne'
  exact ⟨a, by linarith only [b], c.symm, by linarith only [e],
    by linarith only [congrArg (· * yp) f], by linarith only [congrArg (· * yp) g],
    by linarith only [h]⟩

theorem standard : N.HasStandardACR 5 := by
  intro κ
  obtain ⟨_, hx, hs⟩ := exists_positive κ
  exact (robust κ hx hs).1

end EnvZ

end

end CRNT.Examples.RatioClosure
