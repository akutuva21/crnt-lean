import CRNT.Stochastic.StationaryPermanence.AnchoredLaw
import Mathlib.Order.WellQuasiOrder

/-!
# Boundary lifting via Dickson's lemma and point balance

Step C of `docs/stochastic-permanence-plan.md`, proved for **all** weakly reversible mass-action
networks on any fixed bounded concentration box `∀ q, n q ≤ B_box * V`.

Given a near-boundary count `n` reachable from `o V` (where `o V / V → xstar > 0`), let
`J = {q | n q < a₀ * V}` be the low species. By weak reversibility `n` can legally reach `o V`,
whose coordinates are eventually at least `2 * a₀ * V`, so the `J`-projection of `n` admits a
`J`-fireable reaction word that increases every coordinate of `J` by at least `1`. By Dickson's
lemma (`WellQuasiOrdered.pi`), the minimal length of such a word is uniformly bounded by a
constant `L_max` depending only on `N`.

Repeating this word `h = ⌈δ * V⌉₊` times produces a legally reachable lifted state `m` with
`m q / V ≥ min (a₀ / 2) δ` for all species `q`, `|m q / V - n q / V| ≤ C_step * (δ + 1 / V)`,
and stationary mass comparison via `edge_flow_le`:
`p n ≤ p m * exp (C_cost * (δ * V + 1) * (1 + log (1 / δ)))`.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### J-projected word firing and upward closure -/

/-- A single reaction `r` is enabled on coordinates in `J` at count `u`. -/
def EnabledOn (N : Network S) (J : Finset S) (u : S → ℕ) (r : N.R) : Prop :=
  ∀ q ∈ J, (N.reaction r).source q ≤ u q

/-- Update only coordinates in `J` by firing reaction `r`. -/
def stepOn (N : Network S) (J : Finset S) (u : S → ℕ) (r : N.R) : S → ℕ :=
  fun q => if q ∈ J then u q - (N.reaction r).source q + (N.reaction r).target q else u q

/-- A reaction word `w` is fireable on coordinates in `J` starting from `u`. -/
def FireableOn (N : Network S) (J : Finset S) : List N.R → (S → ℕ) → Prop
  | [], _ => True
  | r :: w, u => EnabledOn N J u r ∧ FireableOn N J w (stepOn N J u r)

/-- Apply a reaction word `w` on coordinates in `J` starting from `u`. -/
def applyWordOn (N : Network S) (J : Finset S) : List N.R → (S → ℕ) → (S → ℕ)
  | [], u => u
  | r :: w, u => applyWordOn N J w (stepOn N J u r)

/-- A reaction word `w` is genuinely fireable (all species enabled) starting from `u`. -/
def FireableAll (N : Network S) : List N.R → (S → ℕ) → Prop
  | [], _ => True
  | r :: w, u => N.Enabled u r ∧ FireableAll N w (N.fireCount u r)

/-- Apply a reaction word `w` genuinely starting from `u`. -/
def applyWordAll (N : Network S) : List N.R → (S → ℕ) → (S → ℕ)
  | [], u => u
  | r :: w, u => applyWordAll N w (N.fireCount u r)

/-- Upward monotonicity of `stepOn`: if `u ≤ v` on `J` and `r` is `J`-enabled at `u`,
then `stepOn` preserves the coordinatewise difference on `J`. -/
private theorem stepOn_add_sub (N : Network S) (J : Finset S) {u v : S → ℕ} {r : N.R}
    (huv : ∀ q ∈ J, u q ≤ v q) (hen : EnabledOn N J u r) :
    EnabledOn N J v r ∧
      ∀ q ∈ J, stepOn N J v r q = stepOn N J u r q + (v q - u q) := by
  refine ⟨fun q hq => le_trans (hen q hq) (huv q hq), fun q hq => ?_⟩
  simp only [stepOn, hq, ↓reduceIte]
  have h1 := hen q hq
  have h2 := huv q hq
  omega

/-- Upward monotonicity of `FireableOn` and `applyWordOn`. -/
private theorem fireableOn_mono (N : Network S) (J : Finset S) (w : List N.R) :
    ∀ {u v : S → ℕ}, (∀ q ∈ J, u q ≤ v q) → FireableOn N J w u →
      FireableOn N J w v ∧
        ∀ q ∈ J, applyWordOn N J w v q = applyWordOn N J w u q + (v q - u q) := by
  induction w with
  | nil =>
      intro u v huv _
      refine ⟨trivial, fun q hq => ?_⟩
      simp only [applyWordOn]
      have := huv q hq; omega
  | cons r w ih =>
      intro u v huv ⟨hen, hfw⟩
      obtain ⟨henv, hstep⟩ := stepOn_add_sub N J huv hen
      have hle : ∀ q ∈ J, stepOn N J u r q ≤ stepOn N J v r q := fun q hq => by
        rw [hstep q hq]; omega
      obtain ⟨hfwv, hres⟩ := ih hle hfw
      refine ⟨⟨henv, hfwv⟩, fun q hq => ?_⟩
      simp only [applyWordOn]
      rw [hres q hq, hstep q hq]
      omega

/-- Appending a single reaction to a fireable word. -/
private theorem fireableAll_append_singleton (N : Network S) (w : List N.R) (r : N.R) :
    ∀ {u : S → ℕ}, FireableAll N w u → N.Enabled (applyWordAll N w u) r →
      FireableAll N (w ++ [r]) u ∧
        applyWordAll N (w ++ [r]) u = N.fireCount (applyWordAll N w u) r := by
  induction w with
  | nil =>
      intro u _ hen
      exact ⟨⟨hen, trivial⟩, rfl⟩
  | cons r' w' ih =>
      intro u ⟨hen', hfw'⟩ hen
      obtain ⟨hfw, hres⟩ := ih hfw' hen
      exact ⟨⟨hen', hfw⟩, hres⟩

/-- Extract a genuine fireable word from `ReachPos`. -/
private theorem exists_fireableAll_of_reachPos (N : Network S) (κ : N.RateConstants)
    {n m : S → ℕ} (h : (N.jumpSystem κ).ReachPos n m) :
    ∃ w : List N.R, FireableAll N w n ∧ applyWordAll N w n = m := by
  induction h with
  | refl => exact ⟨[], trivial, rfl⟩
  | @tail a b _ hab ih =>
      rcases ih with ⟨w, hfw, hres⟩
      rcases hab with ⟨r, hr, rfl⟩
      let r' : N.R := r
      have hen : N.Enabled a r' := (stochasticMassActionRate_pos_iff_enabled N κ a r').mp hr
      have hfire : N.fireCount a r' = N.jumpNextCount a r' := by
        funext q; rw [N.fireCount_of_enabled hen]; rfl
      have hhen : N.Enabled (applyWordAll N w n) r' := hres.symm ▸ hen
      obtain ⟨hfw', hres'⟩ := fireableAll_append_singleton N w r' hfw hhen
      refine ⟨w ++ [r'], hfw', ?_⟩
      rw [hres', hres, hfire]
      rfl

/-- Projecting a genuine fireable word to `J` preserves fireability and `J`-coordinates. -/
private theorem fireableOn_of_fireableAll (N : Network S) (J : Finset S) (w : List N.R) :
    ∀ {u : S → ℕ}, FireableAll N w u →
      FireableOn N J w u ∧ ∀ q ∈ J, applyWordOn N J w u q = applyWordAll N w u q := by
  induction w with
  | nil =>
      intro u _
      exact ⟨trivial, fun _ _ => rfl⟩
  | cons r w ih =>
      intro u ⟨hen, hfw⟩
      have henJ : EnabledOn N J u r := fun q _ => hen q
      have hagree : ∀ q ∈ J, stepOn N J u r q = N.fireCount u r q := fun q hq => by
        simp only [stepOn, hq, ↓reduceIte, N.fireCount_of_enabled hen]
      have hcong : ∀ (w' : List N.R) (x y : S → ℕ), (∀ q ∈ J, x q = y q) →
          (FireableOn N J w' x ↔ FireableOn N J w' y) ∧
            ∀ q ∈ J, applyWordOn N J w' x q = applyWordOn N J w' y q := by
        intro w'
        induction w' with
        | nil =>
            intro x y hxy
            exact ⟨Iff.rfl, hxy⟩
        | cons r' w'' ih'' =>
            intro x y hxy
            have hst : ∀ q ∈ J, stepOn N J x r' q = stepOn N J y r' q := fun q hq => by
              simp only [stepOn, hq, ↓reduceIte, hxy q hq]
            have hen_iff : EnabledOn N J x r' ↔ EnabledOn N J y r' := by
              constructor <;> intro h q hq <;> [rw [← hxy q hq]; rw [hxy q hq]] <;> exact h q hq
            obtain ⟨hiff, heq⟩ := ih'' (stepOn N J x r') (stepOn N J y r') hst
            exact ⟨and_congr hen_iff hiff, heq⟩
      obtain ⟨hfwJ, hresJ⟩ := ih hfw
      obtain ⟨hiff, heq⟩ := hcong w (stepOn N J u r) (N.fireCount u r) hagree
      exact ⟨⟨henJ, hiff.mpr hfwJ⟩, fun q hq => (heq q hq).trans (hresJ q hq)⟩

/-- **Dickson uniform length bound**: for every `J : Finset S`, there is a uniform bound `L_J`
such that every count `u` admitting SOME `J`-increasing word admits one of length `≤ L_J`. -/
private theorem exists_uniform_word_length_on (N : Network S) (J : Finset S) :
    ∃ L : ℕ, ∀ u : S → ℕ,
      (∃ w : List N.R, FireableOn N J w u ∧ ∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q) →
      ∃ w : List N.R, w.length ≤ L ∧ FireableOn N J w u ∧
        ∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q := by
  classical
  let Good : (S → ℕ) → Prop := fun u =>
    ∃ w : List N.R, FireableOn N J w u ∧ ∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q
  by_contra hno
  push Not at hno
  have hstep : ∀ L : ℕ, ∃ u : S → ℕ, Good u ∧
      ∀ w : List N.R, FireableOn N J w u → (∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q) →
        L < w.length := by
    intro L
    obtain ⟨u, hgood, hbad⟩ := hno L
    refine ⟨u, hgood, fun w hfw hinc => lt_of_not_ge fun hle => ?_⟩
    obtain ⟨q, hq, hlt⟩ := hbad w hle hfw
    exact not_le_of_gt hlt (hinc q hq)
  let nextPair : ℕ → (S → ℕ) × ℕ := Nat.rec
    (let h0 := hstep 0; (h0.choose, h0.choose_spec.1.choose.length))
    (fun _ prev =>
      let h := hstep prev.2
      (h.choose, h.choose_spec.1.choose.length))
  have hlen_witness : ∀ k, ∃ w : List N.R, w.length = (nextPair k).2 ∧
      FireableOn N J w (nextPair k).1 ∧
      ∀ q ∈ J, (nextPair k).1 q + 1 ≤ applyWordOn N J w (nextPair k).1 q := by
    intro k
    cases k with
    | zero =>
        exact ⟨(hstep 0).choose_spec.1.choose, rfl, (hstep 0).choose_spec.1.choose_spec⟩
    | succ k =>
        exact ⟨(hstep (nextPair k).2).choose_spec.1.choose, rfl,
          (hstep (nextPair k).2).choose_spec.1.choose_spec⟩
  have hmin_gt : ∀ k, ∀ w : List N.R, FireableOn N J w (nextPair (k + 1)).1 →
      (∀ q ∈ J, (nextPair (k + 1)).1 q + 1 ≤ applyWordOn N J w (nextPair (k + 1)).1 q) →
      (nextPair k).2 < w.length := fun k => (hstep (nextPair k).2).choose_spec.2
  have hmono_len : StrictMono (fun k => (nextPair k).2) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨w, hwl, hfw, hinc⟩ := hlen_witness (k + 1)
    rw [← hwl]
    exact hmin_gt k w hfw hinc
  have hwqo : WellQuasiOrdered (fun a b : S → ℕ => ∀ q : S, a q ≤ b q) :=
    WellQuasiOrdered.pi fun _ => wellQuasiOrdered_le
  obtain ⟨i, j, hij, hle⟩ := hwqo (fun k => (nextPair k).1)
  obtain ⟨wi, hwil, hfwi, hinci⟩ := hlen_witness i
  obtain ⟨hfwj, hresj⟩ := fireableOn_mono N J wi (fun q _ => hle q) hfwi
  have hincj : ∀ q ∈ J, (nextPair j).1 q + 1 ≤ applyWordOn N J wi (nextPair j).1 q := by
    intro q hq
    rw [hresj q hq]
    have h1 := hinci q hq
    have h2 := hle q
    omega
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hgt : (nextPair j').2 < wi.length := hmin_gt j' wi hfwj hincj
  have hle_ij' : i ≤ j' := by omega
  have hle_len : (nextPair i).2 ≤ (nextPair j').2 := hmono_len.monotone hle_ij'
  omega

/-- Uniform word length bound across all subsets `J : Finset S`. -/
theorem exists_uniform_word_length (N : Network S) :
    ∃ L_max : ℕ, 1 ≤ L_max ∧ ∀ (J : Finset S) (u : S → ℕ),
      (∃ w : List N.R, FireableOn N J w u ∧ ∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q) →
      ∃ w : List N.R, w.length ≤ L_max ∧ FireableOn N J w u ∧
        ∀ q ∈ J, u q + 1 ≤ applyWordOn N J w u q := by
  classical
  choose L_of hL_of using fun J : Finset S => exists_uniform_word_length_on N J
  refine ⟨1 + Finset.univ.sup L_of, by omega, fun J u hu => ?_⟩
  obtain ⟨w, hwl, hfw, hinc⟩ := hL_of J u hu
  have hle : L_of J ≤ Finset.univ.sup L_of := Finset.le_sup (Finset.mem_univ J)
  exact ⟨w, by omega, hfw, hinc⟩

/-! ### Elementary factorial and rate bounds -/

private theorem descFactorial_mono_left {a b : ℕ} (hab : a ≤ b) (k : ℕ) :
    a.descFactorial k ≤ b.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih

/-- For every `y, j : ℕ`, `(j + 1)^y ≤ (y + j).descFactorial y`. -/
private theorem pow_le_descFactorial_add (y j : ℕ) :
    (j + 1) ^ y ≤ (y + j).descFactorial y := by
  induction y with
  | zero => simp
  | succ y ih =>
      rw [Nat.pow_succ, Nat.succ_add, Nat.descFactorial_succ]
      have h1 : (y + j + 1) - y = j + 1 := by omega
      rw [h1]
      have hmono : (y + j).descFactorial y ≤ (y + j + 1).descFactorial y :=
        descFactorial_mono_left (by omega) y
      rw [mul_comm]
      exact Nat.mul_le_mul (by omega) (le_trans ih hmono)

/-- Elementary Stirling-type bound: `h^h / h! ≤ exp h` for all `h : ℕ`. -/
private theorem pow_div_factorial_le_exp (h : ℕ) :
    (h : ℝ) ^ h / (h.factorial : ℝ) ≤ Real.exp (h : ℝ) :=
  Real.pow_div_factorial_le_exp (h : ℝ) (Nat.cast_nonneg h) h

/-- Product of `V / (j + 1)` for `j = 0, ..., h - 1` is at most `exp (h * (1 + log (V / h)))`. -/
private theorem prod_div_succ_le_exp {V : ℝ} (hV : 0 < V) {h : ℕ} (hh : 1 ≤ h) :
    ∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1)) ≤
      Real.exp ((h : ℝ) * (1 + Real.log (V / (h : ℝ)))) := by
  have hh_pos : (0 : ℝ) < h := by exact_mod_cast hh
  have hfact : ∀ m : ℕ, ∏ j ∈ Finset.range m, ((j : ℝ) + 1) = (m.factorial : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        ring
  have hprod : ∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1)) =
      V ^ h / (h.factorial : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, hfact h]
  rw [hprod]
  have hsplit : V ^ h / (h.factorial : ℝ) =
      ((h : ℝ) ^ h / (h.factorial : ℝ)) * (V / (h : ℝ)) ^ h := by
    rw [div_pow]
    have hne : (h : ℝ) ^ h ≠ 0 := pow_ne_zero h hh_pos.ne'
    field_simp [hne]
  rw [hsplit]
  have h1 : (h : ℝ) ^ h / (h.factorial : ℝ) ≤ Real.exp (h : ℝ) := pow_div_factorial_le_exp h
  have h2 : (V / (h : ℝ)) ^ h = Real.exp ((h : ℝ) * Real.log (V / (h : ℝ))) := by
    rw [Real.exp_nat_mul, Real.exp_log (div_pos hV hh_pos)]
  calc ((h : ℝ) ^ h / (h.factorial : ℝ)) * (V / (h : ℝ)) ^ h
      ≤ Real.exp (h : ℝ) * Real.exp ((h : ℝ) * Real.log (V / (h : ℝ))) := by
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = Real.exp ((h : ℝ) * (1 + Real.log (V / (h : ℝ)))) := by
        rw [← Real.exp_add]; congr 1; ring

private theorem prod_cost_le_exp {V δ K_ratio : ℝ} {h wlen L_max q_max : ℕ}
    (hV : 0 < V) (hδ : 0 < δ) (hK : 1 ≤ K_ratio) (hh1 : 1 ≤ h) (hh_ge : δ * V ≤ (h : ℝ))
    (hh_lt : (h : ℝ) < δ * V + 1) (hwl : wlen ≤ L_max) (hlog_pos : 0 < Real.log (1 / δ)) :
    ∏ j ∈ Finset.range h, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ wlen ≤
      Real.exp (((L_max : ℝ) * (Real.log K_ratio + (q_max : ℝ))) *
        (δ * V + 1) * (1 + Real.log (1 / δ))) := by
  have hK_pos : 0 < K_ratio := by linarith
  have hprod_eq : ∏ j ∈ Finset.range h, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ wlen =
      (K_ratio ^ h * (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max) ^ wlen := by
    rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      Finset.prod_pow]
  rw [hprod_eq]
  have hfac := prod_div_succ_le_exp hV hh1
  have hlog_le : Real.log (V / (h : ℝ)) ≤ Real.log (1 / δ) := by
    refine Real.log_le_log (div_pos hV (by exact_mod_cast hh1)) ?_
    rw [div_le_div_iff₀ (by exact_mod_cast hh1) hδ]
    linarith
  have hinner : K_ratio ^ h * (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max ≤
      Real.exp ((h : ℝ) * (Real.log K_ratio + (q_max : ℝ)) * (1 + Real.log (1 / δ))) := by
    have hK_eq : K_ratio ^ h = Real.exp ((h : ℝ) * Real.log K_ratio) := by
      rw [Real.exp_nat_mul, Real.exp_log hK_pos]
    have hfac_pow : (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max ≤
        Real.exp ((q_max : ℝ) * ((h : ℝ) * (1 + Real.log (1 / δ)))) := by
      calc (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max
          ≤ (Real.exp ((h : ℝ) * (1 + Real.log (V / (h : ℝ))))) ^ q_max :=
            pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hfac q_max
        _ = Real.exp ((q_max : ℝ) * ((h : ℝ) * (1 + Real.log (V / (h : ℝ))))) := by
            rw [← Real.exp_nat_mul]
        _ ≤ Real.exp ((q_max : ℝ) * ((h : ℝ) * (1 + Real.log (1 / δ)))) := by
            refine Real.exp_le_exp.mpr ?_
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    calc K_ratio ^ h * (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max
        ≤ Real.exp ((h : ℝ) * Real.log K_ratio) *
            Real.exp ((q_max : ℝ) * ((h : ℝ) * (1 + Real.log (1 / δ)))) := by
          rw [hK_eq]; exact mul_le_mul_of_nonneg_left hfac_pow (Real.exp_pos _).le
      _ = Real.exp ((h : ℝ) * Real.log K_ratio +
            (q_max : ℝ) * ((h : ℝ) * (1 + Real.log (1 / δ)))) := (Real.exp_add _ _).symm
      _ ≤ Real.exp ((h : ℝ) * (Real.log K_ratio + (q_max : ℝ)) * (1 + Real.log (1 / δ))) := by
          refine Real.exp_le_exp.mpr ?_
          have hlogK_nn : 0 ≤ Real.log K_ratio := Real.log_nonneg hK
          have hterm : 0 ≤ (h : ℝ) * Real.log K_ratio * Real.log (1 / δ) := by positivity
          linarith
  calc (K_ratio ^ h * (∏ j ∈ Finset.range h, (V / ((j : ℝ) + 1))) ^ q_max) ^ wlen
      ≤ (Real.exp ((h : ℝ) * (Real.log K_ratio + (q_max : ℝ)) * (1 + Real.log (1 / δ)))) ^ wlen :=
        pow_le_pow_left₀ (mul_nonneg (pow_nonneg hK_pos.le _)
          (pow_nonneg (Finset.prod_nonneg fun _ _ => by positivity) _)) hinner wlen
    _ = Real.exp ((wlen : ℝ) * ((h : ℝ) * (Real.log K_ratio + (q_max : ℝ)) *
          (1 + Real.log (1 / δ)))) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (((L_max : ℝ) * (Real.log K_ratio + (q_max : ℝ))) *
          (δ * V + 1) * (1 + Real.log (1 / δ))) := by
        refine Real.exp_le_exp.mpr ?_
        have hwl' : (wlen : ℝ) ≤ L_max := by exact_mod_cast hwl
        have hlogK_nn : 0 ≤ Real.log K_ratio := Real.log_nonneg hK
        have h1 : (wlen : ℝ) * (h : ℝ) ≤ (L_max : ℝ) * (δ * V + 1) :=
          mul_le_mul hwl' hh_lt.le (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have h2 := mul_le_mul_of_nonneg_right h1
          (mul_nonneg (show 0 ≤ Real.log K_ratio + (q_max : ℝ) by positivity)
            (show 0 ≤ 1 + Real.log (1 / δ) by linarith))
        linarith

/-! ### Main boundary lifting theorem (Step C) -/

set_option maxHeartbeats 600000 in
/-- **Step C (Boundary lifting on any bounded concentration box).**
For any weakly reversible network `N`, positive rates `κ`, anchor family `o V / V → xstar > 0`,
and concentration box bound `B_box > 0`, there exist constants `a₀, C_step, C_cost > 0` such that
for any sufficiently small lift size `δ > 0` and all sufficiently large `V`, any reachable state `n`
in the box `n / V ≤ B_box` can be lifted to a reachable state `m` with all coordinates
`≥ min (a₀ / 2) δ`, displacement `|m / V - n / V| ≤ C_step * (δ + 1 / V)`, and stationary mass
comparison `p n ≤ p m * exp (C_cost * (δ * V + 1) * (1 + log (1 / δ)))`. -/
theorem boundary_lift_exists (N : Network S) [Nonempty S] (κ : N.RateConstants)
    (hWR : N.WeaklyReversible)
    (xstar : Concentration S) (hxstar : xstar.Positive)
    (o : ℝ → S → ℕ) (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q)))
    (B_box : ℝ) (hB_box : 0 < B_box) :
    ∃ (a₀ C_step C_cost : ℝ), 0 < a₀ ∧ 0 < C_step ∧ 0 < C_cost ∧
      ∀ (δ : ℝ), 0 < δ → C_step * δ ≤ a₀ / 4 →
        ∀ᶠ V : ℝ in atTop, ∃ hV : 0 < V,
          ∀ (p : (S → ℕ) → ℝ),
            (∀ n, 0 ≤ p n) →
            N.IsCMEStationary (N.volumeScale κ V hV) p →
            ∀ (n : S → ℕ),
              (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) n →
              (∀ q, (n q : ℝ) ≤ B_box * V) →
              ∃ m : S → ℕ,
                (N.jumpSystem (N.volumeScale κ V hV)).ReachPos (o V) m ∧
                (∀ q, min (a₀ / 2) δ ≤ (m q : ℝ) / V) ∧
                (∀ q, |(m q : ℝ) / V - (n q : ℝ) / V| ≤ C_step * (δ + 1 / V)) ∧
                p n ≤ p m * Real.exp (C_cost * (δ * V + 1) * (1 + Real.log (1 / δ))) := by
  classical
  -- 1. Uniform constants depending only on `N`, `κ`, `xstar`, `B_box`
  obtain ⟨L_max, hL_max1, hL_unif⟩ := exists_uniform_word_length N
  set M_src : ℕ := 1 + ∑ r : N.R, ∑ q : S, ((N.reaction r).source q + (N.reaction r).target q)
    with hM_src_def
  have hM_src1 : 1 ≤ M_src := by omega
  have hsrc_le : ∀ r q, (N.reaction r).source q ≤ M_src := fun r q => by
    have h1 : (N.reaction r).source q + (N.reaction r).target q ≤
        ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') :=
      Finset.single_le_sum (f := fun q' => (N.reaction r).source q' + (N.reaction r).target q')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have h2 : ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') ≤
        ∑ r' : N.R, ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q') :=
      Finset.single_le_sum
        (f := fun r' => ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  have htgt_le : ∀ r q, (N.reaction r).target q ≤ M_src := fun r q => by
    have h1 : (N.reaction r).source q + (N.reaction r).target q ≤
        ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') :=
      Finset.single_le_sum (f := fun q' => (N.reaction r).source q' + (N.reaction r).target q')
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have h2 : ∑ q' : S, ((N.reaction r).source q' + (N.reaction r).target q') ≤
        ∑ r' : N.R, ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q') :=
      Finset.single_le_sum
        (f := fun r' => ∑ q' : S, ((N.reaction r').source q' + (N.reaction r').target q'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
    omega
  set q_max : ℕ := 1 + Finset.univ.sup (fun r : N.R => N.srcMol r) with hq_max_def
  have hq_max1 : 1 ≤ q_max := by omega
  have hmol_le : ∀ r : N.R, N.srcMol r ≤ q_max := fun r => by
    have := Finset.le_sup (f := fun r : N.R => N.srcMol r) (Finset.mem_univ r)
    omega
  set x_min : ℝ := Finset.univ.inf' Finset.univ_nonempty xstar with hx_min_def
  have hx_min_pos : 0 < x_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun q _ => hxstar q
  set a₀ : ℝ := min 1 (x_min / 4) with ha₀_def
  have ha₀_pos : 0 < a₀ := lt_min zero_lt_one (by positivity)
  have ha₀_le1 : a₀ ≤ 1 := min_le_left _ _
  have ha₀_le_x : ∀ q : S, 4 * a₀ ≤ xstar q := fun q => by
    have h1 : a₀ ≤ x_min / 4 := min_le_right _ _
    have h2 : x_min ≤ xstar q := Finset.inf'_le xstar (Finset.mem_univ q)
    linarith
  set C_step : ℝ := (L_max : ℝ) * (M_src : ℝ) with hC_step_def
  have hC_step_ge1 : 1 ≤ C_step := by
    have h1 : (1 : ℝ) ≤ L_max := by exact_mod_cast hL_max1
    have h2 : (1 : ℝ) ≤ M_src := by exact_mod_cast hM_src1
    nlinarith
  have hC_step_pos : 0 < C_step := by linarith
  -- Rate ratio constants on the enlarged box `B_big = B_box + a₀`
  set B_big : ℝ := B_box + a₀ with hB_big_def
  have hB_big_pos : 0 < B_big := by linarith
  obtain ⟨ρ, hρ_pos, hκb⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : N.R, ρ ≤ κ.k r := by
    by_cases hne : (Finset.univ : Finset N.R).Nonempty
    · exact ⟨Finset.univ.inf' hne κ.k,
        (Finset.lt_inf'_iff hne).mpr fun r _ => κ.positive r,
        fun r => Finset.inf'_le κ.k (Finset.mem_univ r)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ⟨1, zero_lt_one, fun r => absurd (Finset.mem_univ r) (by simp [hne])⟩
  set c_min : ℝ := ρ * (a₀ / 4) ^ q_max with hc_min_def
  have hc_min_pos : 0 < c_min := mul_pos hρ_pos (pow_pos (by positivity) q_max)
  set C_exit : ℝ := 1 + ∑ r : N.R,
    κ.k r * ((B_big + N.srcMol r + 1) ^ N.srcMol r) ^ Fintype.card S with hC_exit_def
  have hC_exit_pos : 0 < C_exit := by
    have : 0 ≤ ∑ r : N.R, κ.k r * ((B_big + N.srcMol r + 1) ^ N.srcMol r) ^ Fintype.card S :=
      Finset.sum_nonneg fun r _ => mul_nonneg (κ.positive r).le (by positivity)
    linarith
  set K_ratio : ℝ := max 1 (C_exit / c_min) with hK_ratio_def
  have hK_ratio_ge1 : 1 ≤ K_ratio := le_max_left _ _
  have hK_ratio_pos : 0 < K_ratio := by linarith
  set C_cost : ℝ := (L_max : ℝ) * (Real.log K_ratio + (q_max : ℝ)) with hC_cost_def
  have hC_cost_pos : 0 < C_cost := by
    have hL : (1 : ℝ) ≤ L_max := by exact_mod_cast hL_max1
    have hq : (1 : ℝ) ≤ q_max := by exact_mod_cast hq_max1
    have hlog : 0 ≤ Real.log K_ratio := Real.log_nonneg hK_ratio_ge1
    nlinarith
  refine ⟨a₀, C_step, C_cost, ha₀_pos, hC_step_pos, hC_cost_pos, fun δ hδ hδ_small => ?_⟩
  have hδ_le_quarter : δ ≤ 1 / 4 := by nlinarith [ha₀_le1, hC_step_ge1]
  have h1_div_δ_gt1 : 1 < 1 / δ := by
    rw [lt_div_iff₀ hδ]; linarith
  have hlog_invδ_pos : 0 < Real.log (1 / δ) := Real.log_pos h1_div_δ_gt1
  -- Thresholds on `V`
  have hev_anchor : ∀ᶠ V : ℝ in atTop, ∀ q : S, 2 * a₀ * V ≤ (o V q : ℝ) := by
    have hq : ∀ q : S, ∀ᶠ V : ℝ in atTop, 2 * a₀ ≤ (o V q : ℝ) / V := fun q => by
      exact (ho q).eventually (Ici_mem_nhds (by linarith [ha₀_le_x q, ha₀_pos]))
    filter_upwards [eventually_gt_atTop (0 : ℝ), Filter.eventually_all.mpr hq] with V hV hqV q
    exact (le_div_iff₀ hV).mp (hqV q)
  have hev_V : ∀ᶠ V : ℝ in atTop,
      1 ≤ V ∧ C_step ≤ (a₀ / 4) * V ∧ (M_src : ℝ) ≤ (a₀ / 4) * V ∧ 1 / δ ≤ V := by
    filter_upwards [eventually_ge_atTop (1 : ℝ),
      eventually_ge_atTop (4 * C_step / a₀),
      eventually_ge_atTop (4 * (M_src : ℝ) / a₀),
      eventually_ge_atTop (1 / δ)] with V hV1 hV2 hV3 hV4
    refine ⟨hV1, ?_, ?_, hV4⟩
    · have h := mul_le_mul_of_nonneg_left hV2 (show 0 ≤ a₀ / 4 by positivity)
      have heq : a₀ / 4 * (4 * C_step / a₀) = C_step := by field_simp [ha₀_pos.ne']
      linarith
    · have h := mul_le_mul_of_nonneg_left hV3 (show 0 ≤ a₀ / 4 by positivity)
      have heq : a₀ / 4 * (4 * (M_src : ℝ) / a₀) = (M_src : ℝ) := by field_simp [ha₀_pos.ne']
      linarith
  filter_upwards [hev_anchor, hev_V] with V hanchor ⟨hV1, hVC, hVM, hVδ⟩
  have hV : 0 < V := by linarith
  refine ⟨hV, fun p hp0 hpcme n hreach hnbox => ?_⟩
  set κV := N.volumeScale κ V hV with hκV_def
  let J : Finset S := Finset.univ.filter fun q => (n q : ℝ) < a₀ * V
  -- If `J` is empty, `n` already has all coordinates `≥ a₀ * V`; no lift needed!
  by_cases hJemp : J = ∅
  · refine ⟨n, hreach, fun q => ?_, fun q => ?_, ?_⟩
    · have hnot : q ∉ J := by simp [hJemp]
      have hge : a₀ * V ≤ (n q : ℝ) := by
        by_contra hlt
        push Not at hlt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩)
      have hdiv : a₀ ≤ (n q : ℝ) / V := (le_div_iff₀ hV).mpr hge
      exact le_trans (min_le_left _ _) (by linarith)
    · rw [sub_self, abs_zero]; positivity
    · have hexp_ge1 : 1 ≤ Real.exp (C_cost * (δ * V + 1) * (1 + Real.log (1 / δ))) :=
        Real.one_le_exp (by positivity)
      nlinarith [hp0 n]
  · -- `J` is nonempty: extract short `J`-increasing word `w`
    have hreach_back : (N.jumpSystem κV).ReachPos n (o V) := N.reachPos_symm κV hWR hreach
    obtain ⟨w₀, hfw₀, hres₀⟩ := exists_fireableAll_of_reachPos N κV hreach_back
    obtain ⟨hfw₀J, hres₀J⟩ := fireableOn_of_fireableAll N J w₀ hfw₀
    have hinc₀ : ∀ q ∈ J, n q + 1 ≤ applyWordOn N J w₀ n q := by
      intro q hq
      rw [hres₀J q hq, hres₀]
      have hnq : (n q : ℝ) < a₀ * V := (Finset.mem_filter.mp hq).2
      have hoq : 2 * a₀ * V ≤ (o V q : ℝ) := hanchor q
      have hlt : (n q : ℝ) < (o V q : ℝ) := by nlinarith [ha₀_pos, hV]
      have hltN : n q < o V q := by exact_mod_cast hlt
      omega
    obtain ⟨w, hwl, hfwJ, hincJ⟩ := hL_unif J n ⟨w₀, hfw₀J, hinc₀⟩
    -- Number of repetitions `h = ⌈δ * V⌉₊`
    set h : ℕ := ⌈δ * V⌉₊ with hh_def
    have hδV_ge1 : 1 ≤ δ * V := by
      have := mul_le_mul_of_nonneg_left hVδ hδ.le
      rwa [mul_one_div_cancel hδ.ne'] at this
    have hh_ge1 : 1 ≤ h := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have : δ * V ≤ 0 := Nat.ceil_eq_zero.mp h0
      linarith)
    have hh_ge : δ * V ≤ (h : ℝ) := Nat.le_ceil _
    have hh_lt : (h : ℝ) < δ * V + 1 := Nat.ceil_lt_add_one (by positivity)
    have hh_step_le : (h : ℝ) * C_step ≤ (a₀ / 2) * V := by
      have h1 : (h : ℝ) * C_step ≤ (δ * V + 1) * C_step :=
        mul_le_mul_of_nonneg_right hh_lt.le hC_step_pos.le
      have h2 : δ * V * C_step ≤ (a₀ / 4) * V := by
        have := mul_le_mul_of_nonneg_right hδ_small hV.le
        linarith
      linarith [hVC]
    -- Helper: single repetition of `w` from any `u` with `u|_J ≥ n|_J + j` and `u|_{Jᶜ} ≥ a₀ V - b`
    -- Let's prove by induction on `k ≤ h` the state `u_k` after `k` repetitions of `w`!
    have hind : ∀ k : ℕ, k ≤ h →
        ∃ u : S → ℕ,
          (N.jumpSystem κV).ReachPos (o V) u ∧
          (∀ q ∈ J, n q + k ≤ u q) ∧
          (∀ q, |(u q : ℝ) - (n q : ℝ)| ≤ (k : ℝ) * (w.length : ℝ) * (M_src : ℝ)) ∧
          p n ≤ p u * ∏ j ∈ Finset.range k, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ w.length := by
      intro k hk
      induction k with
      | zero =>
          refine ⟨n, hreach, fun q _ => le_rfl, fun q => by simp, by simp⟩
      | succ k ih =>
          obtain ⟨u, hru, huJ, hudisp, hpu⟩ := ih (Nat.le_of_succ_le hk)
          -- Fire `w` step by step from `u`, tracking displacement, `J`-offset `k`, and `edge_flow_le`
          have hword_step : ∀ (pre suf : List N.R) (cur_n cur_u : S → ℕ),
              w = pre ++ suf →
              FireableOn N J suf cur_n →
              (∀ q ∈ J, cur_n q + k ≤ cur_u q) →
              (∀ q, |(cur_u q : ℝ) - (n q : ℝ)| ≤
                ((k : ℝ) * (w.length : ℝ) + (pre.length : ℝ)) * (M_src : ℝ)) →
              (N.jumpSystem κV).ReachPos (o V) cur_u →
              ∃ end_u : S → ℕ,
                (N.jumpSystem κV).ReachPos (o V) end_u ∧
                (∀ q ∈ J, applyWordOn N J suf cur_n q + k ≤ end_u q) ∧
                (∀ q, |(end_u q : ℝ) - (n q : ℝ)| ≤
                  ((k : ℝ) * (w.length : ℝ) + (w.length : ℝ)) * (M_src : ℝ)) ∧
                p cur_u ≤ p end_u * (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) ^ suf.length := by
            intro pre suf
            induction suf generalizing pre with
            | nil =>
                intro cur_n cur_u hw _ hcurJ hcurd hrcur
                have hpl : pre.length = w.length := by rw [hw, List.append_nil]
                refine ⟨cur_u, hrcur, hcurJ, fun q => ?_, by simp⟩
                simpa [hpl] using hcurd q
            | cons r suf ih_suf =>
                intro cur_n cur_u hw ⟨henJ, hfw_suf⟩ hcurJ hcurd hrcur
                -- Show `r` is genuinely enabled at `cur_u`
                have hlen_bound : ((k : ℝ) * (w.length : ℝ) + (pre.length : ℝ)) * (M_src : ℝ) ≤
                    (a₀ / 2) * V := by
                  have hpre_lt : pre.length + 1 ≤ w.length := by
                    have := congrArg List.length hw
                    simp at this; omega
                  have h1 : (k : ℝ) * (w.length : ℝ) + (pre.length : ℝ) ≤
                      ((k + 1 : ℕ) : ℝ) * (L_max : ℝ) := by
                    have hwl' : (w.length : ℝ) ≤ L_max := by exact_mod_cast hwl
                    have hpre' : (pre.length : ℝ) ≤ w.length := by exact_mod_cast (by omega : pre.length ≤ w.length)
                    push_cast
                    nlinarith [Nat.cast_nonneg (α := ℝ) k]
                  have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hk
                  calc ((k : ℝ) * (w.length : ℝ) + (pre.length : ℝ)) * (M_src : ℝ)
                      ≤ ((k + 1 : ℕ) : ℝ) * (L_max : ℝ) * (M_src : ℝ) :=
                        mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
                    _ ≤ (h : ℝ) * C_step := by
                        rw [hC_step_def, mul_assoc]
                        exact mul_le_mul_of_nonneg_right hk1 (by positivity)
                    _ ≤ (a₀ / 2) * V := hh_step_le
                have hcur_notJ : ∀ q ∉ J, (a₀ / 2) * V ≤ (cur_u q : ℝ) := by
                  intro q hq
                  have hnq : a₀ * V ≤ (n q : ℝ) := by
                    by_contra hlt; push Not at hlt
                    exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩)
                  have hdisp := hcurd q
                  have hlo := neg_abs_le ((cur_u q : ℝ) - (n q : ℝ))
                  linarith
                have hen_all : N.Enabled cur_u r := by
                  intro q
                  by_cases hq : q ∈ J
                  · have h1 := henJ q hq
                    have h2 := hcurJ q hq
                    omega
                  · have h1 := hcur_notJ q hq
                    have h2 : ((N.reaction r).source q : ℝ) ≤ (M_src : ℝ) := by
                      exact_mod_cast hsrc_le r q
                    have h3 : ((N.reaction r).source q : ℝ) ≤ (cur_u q : ℝ) := by
                      linarith [hVM]
                    exact_mod_cast h3
                -- Next state `nxt_u = fireCount cur_u r`
                set nxt_u := N.fireCount cur_u r with hnxt_u_def
                have hr_nxt : (N.jumpSystem κV).ReachPos (o V) nxt_u := by
                  have hfire_eq : nxt_u = N.jumpNextCount cur_u r := by
                    funext q; rw [hnxt_u_def, N.fireCount_of_enabled hen_all]; rfl
                  rw [hfire_eq]
                  exact hrcur.tail ⟨r, (stochasticMassActionRate_pos_iff_enabled N κV cur_u r).mpr hen_all, rfl⟩
                have hnxtJ : ∀ q ∈ J, stepOn N J cur_n r q + k ≤ nxt_u q := by
                  intro q hq
                  simp only [stepOn, hq, ↓reduceIte, hnxt_u_def, N.fireCount_of_enabled hen_all]
                  have h1 := henJ q hq
                  have h2 := hcurJ q hq
                  omega
                have hnxtd : ∀ q, |(nxt_u q : ℝ) - (n q : ℝ)| ≤
                    ((k : ℝ) * (w.length : ℝ) + ((pre ++ [r]).length : ℝ)) * (M_src : ℝ) := by
                  intro q
                  have hstep_diff : |(nxt_u q : ℝ) - (cur_u q : ℝ)| ≤ (M_src : ℝ) := by
                    rw [hnxt_u_def, N.fireCount_of_enabled hen_all]
                    have hs := hen_all q
                    have hcast : ((cur_u q - (N.reaction r).source q + (N.reaction r).target q : ℕ) : ℝ) -
                        (cur_u q : ℝ) = ((N.reaction r).target q : ℝ) - ((N.reaction r).source q : ℝ) := by
                      rw [Nat.cast_add, Nat.cast_sub hs]; ring
                    rw [hcast]
                    have hsrc' : ((N.reaction r).source q : ℝ) ≤ M_src := by exact_mod_cast hsrc_le r q
                    have htgt' : ((N.reaction r).target q : ℝ) ≤ M_src := by exact_mod_cast htgt_le r q
                    rw [abs_le]
                    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((N.reaction r).source q),
                      Nat.cast_nonneg (α := ℝ) ((N.reaction r).target q)]
                  have htri : |(nxt_u q : ℝ) - (n q : ℝ)| ≤
                      |(nxt_u q : ℝ) - (cur_u q : ℝ)| + |(cur_u q : ℝ) - (n q : ℝ)| := by
                    simpa [sub_add_sub_cancel] using abs_add_le ((nxt_u q : ℝ) - (cur_u q : ℝ))
                      ((cur_u q : ℝ) - (n q : ℝ))
                  have hlen_eq : ((pre ++ [r]).length : ℝ) = (pre.length : ℝ) + 1 := by
                    simp
                  rw [hlen_eq]
                  have hcur_q := hcurd q
                  nlinarith
                -- Bound single-step `edge_flow_le`: `p cur_u ≤ p nxt_u * K_ratio * (V / (k+1))^q_max`
                have hedge : p cur_u ≤ p nxt_u * (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) := by
                  have hef := edge_flow_le N κV hp0 hpcme hen_all
                  -- Lower bound on `stochasticMassActionRate κV cur_u r`
                  have hrate_lo : c_min * V * (((k : ℝ) + 1) / V) ^ q_max ≤
                      N.stochasticMassActionRate κV cur_u r := by
                    rw [N.stochasticRate_volumeScale κ hV cur_u r]
                    unfold densRate
                    have hprod_lo : (a₀ / 4) ^ q_max * (((k : ℝ) + 1) / V) ^ q_max ≤
                        ∏ q : S, ((cur_u q).descFactorial ((N.reaction r).source q) : ℝ) /
                          V ^ ((N.reaction r).source q) := by
                      have hfactor : ∀ q : S,
                          ((a₀ / 4) * (((k : ℝ) + 1) / V)) ^ ((N.reaction r).source q) ≤
                          ((cur_u q).descFactorial ((N.reaction r).source q) : ℝ) /
                            V ^ ((N.reaction r).source q) := by
                        intro q
                        set y := (N.reaction r).source q
                        have hkV_le1 : ((k : ℝ) + 1) / V ≤ 1 := by
                          rw [div_le_one hV]
                          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hk
                          have hh_le_V : (h : ℝ) ≤ V := by
                            have hV4 : 4 ≤ V := by
                              have : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
                              linarith
                            nlinarith
                          push_cast at hk1
                          linarith
                        have ha₀4_le1 : a₀ / 4 ≤ 1 := by linarith [ha₀_le1]
                        by_cases hq : q ∈ J
                        · have hcur_ge : y + k ≤ cur_u q := by
                            have h1 := henJ q hq; have h2 := hcurJ q hq; omega
                          have hdf : (k + 1) ^ y ≤ (cur_u q).descFactorial y :=
                            le_trans (pow_le_descFactorial_add y k)
                              (descFactorial_mono_left hcur_ge y)
                          have hdfR : (((k : ℝ) + 1) / V) ^ y ≤
                              ((cur_u q).descFactorial y : ℝ) / V ^ y := by
                            rw [div_pow]
                            refine div_le_div_of_nonneg_right ?_ (by positivity)
                            exact_mod_cast hdf
                          refine le_trans ?_ hdfR
                          refine pow_le_pow_left₀ (by positivity) ?_ y
                          have : (a₀ / 4) * (((k : ℝ) + 1) / V) ≤ 1 * (((k : ℝ) + 1) / V) :=
                            mul_le_mul_of_nonneg_right ha₀4_le1 (by positivity)
                          linarith
                        · have hcur_ge : (a₀ / 2) * V ≤ (cur_u q : ℝ) := hcur_notJ q hq
                          have hdf_ge : ((a₀ / 4) * V) ^ y ≤ ((cur_u q).descFactorial y : ℝ) := by
                            have hbase : ∀ j : ℕ, j < y → (a₀ / 4) * V ≤ ((cur_u q - j : ℕ) : ℝ) := by
                              intro j hj
                              have hyM : (y : ℝ) ≤ M_src := by exact_mod_cast hsrc_le r q
                              have hjle : j ≤ cur_u q := le_trans hj.le (hen_all q)
                              rw [Nat.cast_sub hjle]
                              have hjR : (j : ℝ) ≤ M_src := by
                                have : (j : ℝ) ≤ y := by exact_mod_cast hj.le
                                linarith
                              linarith [hVM]
                            have hgen : ∀ y' : ℕ, y' ≤ y →
                                ((a₀ / 4) * V) ^ y' ≤ ((cur_u q).descFactorial y' : ℝ) := by
                              intro y'
                              induction y' with
                              | zero => intro _; simp
                              | succ y' ihy =>
                                  intro hy'
                                  rw [pow_succ, Nat.descFactorial_succ, Nat.cast_mul, mul_comm]
                                  have hlast : (a₀ / 4) * V ≤ ((cur_u q - y' : ℕ) : ℝ) :=
                                    hbase y' (Nat.lt_of_succ_le hy')
                                  have hprev : ((a₀ / 4) * V) ^ y' ≤ ((cur_u q).descFactorial y' : ℝ) :=
                                    ihy (Nat.le_of_succ_le hy')
                                  exact mul_le_mul hlast hprev (by positivity) (by positivity)
                            exact hgen y le_rfl
                          have hdfR : (a₀ / 4) ^ y ≤ ((cur_u q).descFactorial y : ℝ) / V ^ y := by
                            rw [le_div_iff₀ (pow_pos hV y)]
                            simpa [mul_pow] using hdf_ge
                          refine le_trans ?_ hdfR
                          refine pow_le_pow_left₀ (by positivity) ?_ y
                          have : (a₀ / 4) * (((k : ℝ) + 1) / V) ≤ (a₀ / 4) * 1 :=
                            mul_le_mul_of_nonneg_left hkV_le1 (by positivity)
                          linarith
                      have hprod_ge : ((a₀ / 4) * (((k : ℝ) + 1) / V)) ^ (N.srcMol r) ≤
                          ∏ q : S, ((cur_u q).descFactorial ((N.reaction r).source q) : ℝ) /
                            V ^ ((N.reaction r).source q) := by
                        unfold srcMol
                        rw [← Finset.prod_pow_eq_pow_sum]
                        exact Finset.prod_le_prod₀ (fun q _ => by positivity) (fun q _ => hfactor q)
                      have hbase_le1 : (a₀ / 4) * (((k : ℝ) + 1) / V) ≤ 1 := by
                        have h1 : a₀ / 4 ≤ 1 := by linarith [ha₀_le1]
                        have hkV_le1 : ((k : ℝ) + 1) / V ≤ 1 := by
                          rw [div_le_one hV]
                          have hk1 : ((k + 1 : ℕ) : ℝ) ≤ (h : ℝ) := by exact_mod_cast hk
                          have hV4 : 4 ≤ V := by
                            have : (4 : ℝ) ≤ 1 / δ := by rw [le_div_iff₀ hδ]; linarith
                            linarith
                          push_cast at hk1
                          nlinarith
                        nlinarith [ha₀_pos]
                      rw [← mul_pow]
                      exact le_trans (pow_le_pow_of_le_one (by positivity) hbase_le1 (hmol_le r))
                        hprod_ge
                    have hkr : ρ ≤ κ.k r := hκb r
                    calc c_min * V * (((k : ℝ) + 1) / V) ^ q_max
                        = V * (ρ * ((a₀ / 4) ^ q_max * (((k : ℝ) + 1) / V) ^ q_max)) := by
                          rw [hc_min_def]; ring
                      _ ≤ V * (κ.k r * ∏ q : S,
                            ((cur_u q).descFactorial ((N.reaction r).source q) : ℝ) /
                              V ^ ((N.reaction r).source q)) := by
                          refine mul_le_mul_of_nonneg_left ?_ hV.le
                          exact mul_le_mul hkr hprod_lo (by positivity) (κ.positive r).le
                  -- Upper bound on `∑ s, stochasticMassActionRate κV nxt_u s`
                  have hrate_hi : ∑ s : N.R, N.stochasticMassActionRate κV nxt_u s ≤ C_exit * V := by
                    have hnxt_box : ∀ q, (nxt_u q : ℝ) ≤ B_big * V := by
                      intro q
                      have h1 := hnxtd q
                      have h2 : ((k : ℝ) * (w.length : ℝ) + ((pre ++ [r]).length : ℝ)) * (M_src : ℝ) ≤
                          a₀ * V := by
                        have hlen_eq : ((pre ++ [r]).length : ℝ) = (pre.length : ℝ) + 1 := by simp
                        rw [hlen_eq]
                        linarith [hlen_bound, hVM]
                      have hhi := le_abs_self ((nxt_u q : ℝ) - (n q : ℝ))
                      have hnq := hnbox q
                      rw [hB_big_def]
                      linarith
                    calc ∑ s : N.R, N.stochasticMassActionRate κV nxt_u s
                        = ∑ s : N.R, V * N.densRate κ V s nxt_u :=
                          Finset.sum_congr rfl fun s _ => N.stochasticRate_volumeScale κ hV nxt_u s
                      _ = V * ∑ s : N.R, N.densRate κ V s nxt_u := by rw [← Finset.mul_sum]
                      _ ≤ V * C_exit := by
                          refine mul_le_mul_of_nonneg_left ?_ hV.le
                          have hsum : ∑ s : N.R, N.densRate κ V s nxt_u ≤
                              ∑ s : N.R, κ.k s * ((B_big + N.srcMol s + 1) ^ N.srcMol s) ^ Fintype.card S :=
                            Finset.sum_le_sum fun s _ => N.densRate_le κ s hV1 hB_big_pos.le nxt_u hnxt_box
                          linarith [hC_exit_def]
                      _ = C_exit * V := by ring
                  -- Combine `hef`, `hrate_lo`, `hrate_hi`
                  have hlo_pos : 0 < c_min * V * (((k : ℝ) + 1) / V) ^ q_max := by positivity
                  have h1 : p cur_u * (c_min * V * (((k : ℝ) + 1) / V) ^ q_max) ≤
                      p nxt_u * (C_exit * V) := by
                    calc p cur_u * (c_min * V * (((k : ℝ) + 1) / V) ^ q_max)
                        ≤ p cur_u * N.stochasticMassActionRate κV cur_u r :=
                          mul_le_mul_of_nonneg_left hrate_lo (hp0 cur_u)
                      _ ≤ p nxt_u * ∑ s, N.stochasticMassActionRate κV nxt_u s := hef
                      _ ≤ p nxt_u * (C_exit * V) :=
                          mul_le_mul_of_nonneg_left hrate_hi (hp0 nxt_u)
                  have h2 : p cur_u ≤ p nxt_u * ((C_exit / c_min) * (V / ((k : ℝ) + 1)) ^ q_max) := by
                    rw [← le_div_iff₀ hlo_pos] at h1
                    refine h1.trans (le_of_eq ?_)
                    rw [div_pow, div_pow]
                    have hk1_ne : ((k : ℝ) + 1) ^ q_max ≠ 0 := by positivity
                    field_simp [hc_min_pos.ne', hV.ne', hk1_ne]
                  refine h2.trans ?_
                  refine mul_le_mul_of_nonneg_left ?_ (hp0 nxt_u)
                  exact mul_le_mul_of_nonneg_right (le_max_right 1 (C_exit / c_min)) (by positivity)
                -- Recurse on `suf`
                have hw' : w = (pre ++ [r]) ++ suf := by simpa [List.append_assoc] using hw
                obtain ⟨end_u, hrend, hendJ, hendd, hpend⟩ :=
                  ih_suf (pre ++ [r]) (stepOn N J cur_n r) nxt_u hw' hfw_suf hnxtJ hnxtd hr_nxt
                refine ⟨end_u, hrend, hendJ, hendd, ?_⟩
                rw [List.length_cons, pow_succ']
                calc p cur_u
                    ≤ p nxt_u * (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) := hedge
                  _ ≤ (p end_u * (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) ^ suf.length) *
                        (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) :=
                      mul_le_mul_of_nonneg_right hpend (by positivity)
                  _ = p end_u * ((K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) *
                        (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) ^ suf.length) := by ring
          -- Apply `hword_step` to `pre = []`, `suf = w`, `cur_n = n`, `cur_u = u`
          obtain ⟨u', hru', hu'J, hu'd, hpu'⟩ :=
            hword_step [] w n u rfl hfwJ huJ (by simpa using hudisp) hru
          refine ⟨u', hru', fun q hq => ?_, fun q => ?_, ?_⟩
          · have h1 := hincJ q hq
            have h2 := hu'J q hq
            omega
          · have h1 := hu'd q
            push_cast
            linarith
          · rw [Finset.prod_range_succ]
            calc p n
                ≤ p u * ∏ j ∈ Finset.range k, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ w.length := hpu
              _ ≤ (p u' * (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) ^ w.length) *
                    ∏ j ∈ Finset.range k, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ w.length :=
                  mul_le_mul_of_nonneg_right hpu' (Finset.prod_nonneg fun _ _ => by positivity)
              _ = p u' * ((∏ j ∈ Finset.range k, (K_ratio * (V / ((j : ℝ) + 1)) ^ q_max) ^ w.length) *
                    (K_ratio * (V / ((k : ℝ) + 1)) ^ q_max) ^ w.length) := by ring
    -- Apply `hind` at `k = h`!
    obtain ⟨m, hrm, hmJ, hmdisp, hpm⟩ := hind h le_rfl
    refine ⟨m, hrm, fun q => ?_, fun q => ?_, ?_⟩
    · -- Lower bound `min (a₀ / 2) δ ≤ m q / V`
      by_cases hq : q ∈ J
      · have h1 : (h : ℝ) ≤ (m q : ℝ) := by
          have := hmJ q hq; exact_mod_cast (by omega : h ≤ m q)
        have h2 : δ ≤ (m q : ℝ) / V := (le_div_iff₀ hV).mpr (le_trans hh_ge h1)
        exact le_trans (min_le_right _ _) h2
      · have hnq : a₀ * V ≤ (n q : ℝ) := by
          by_contra hlt; push Not at hlt
          exact hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hlt⟩)
        have h1 : |(m q : ℝ) - (n q : ℝ)| ≤ (a₀ / 2) * V := by
          have hwl' : (w.length : ℝ) ≤ L_max := by exact_mod_cast hwl
          calc |(m q : ℝ) - (n q : ℝ)|
              ≤ (h : ℝ) * (w.length : ℝ) * (M_src : ℝ) := hmdisp q
            _ ≤ (h : ℝ) * C_step := by
                rw [hC_step_def, mul_assoc]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hwl' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
            _ ≤ (a₀ / 2) * V := hh_step_le
        have hlo := neg_abs_le ((m q : ℝ) - (n q : ℝ))
        have h2 : a₀ / 2 ≤ (m q : ℝ) / V := (le_div_iff₀ hV).mpr (by linarith)
        exact le_trans (min_le_left _ _) h2
    · -- Displacement `|m q / V - n q / V| ≤ C_step * (δ + 1 / V)`
      have hwl' : (w.length : ℝ) ≤ L_max := by exact_mod_cast hwl
      have hsub : (m q : ℝ) / V - (n q : ℝ) / V = ((m q : ℝ) - (n q : ℝ)) / V := by ring
      rw [hsub, abs_div, abs_of_pos hV, div_le_iff₀ hV]
      calc |(m q : ℝ) - (n q : ℝ)|
          ≤ (h : ℝ) * (w.length : ℝ) * (M_src : ℝ) := hmdisp q
        _ ≤ (h : ℝ) * C_step := by
            rw [hC_step_def, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hwl' (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ ≤ (δ * V + 1) * C_step := mul_le_mul_of_nonneg_right hh_lt.le hC_step_pos.le
        _ = C_step * (δ + 1 / V) * V := by field_simp [hV.ne']
    · -- Cost bound `p n ≤ p m * exp (C_cost * (δ * V + 1) * (1 + log (1 / δ)))`
      refine hpm.trans (mul_le_mul_of_nonneg_left ?_ (hp0 m))
      rw [hC_cost_def]
      exact prod_cost_le_exp hV hδ hK_ratio_ge1 hh_ge1 hh_ge hh_lt hwl hlog_invδ_pos

end CRNT.Network.StationaryPermanence
