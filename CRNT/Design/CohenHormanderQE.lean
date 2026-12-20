import CRNT.Design.RealClosedIVT
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Pairwise

/-!
# Cohen–Hörmander Quantifier Elimination over Real Closed Fields

Proves one-variable and multi-variable quantifier elimination for polynomial sign formulas
over any real closed field `K` extending `ℝ`, using only:
* Polynomial IVT (`exists_isRoot_of_sign_change`) and Rolle's theorem (`exists_deriv_isRoot_of_eq`)
  from `CRNT.Design.RealClosedIVT`, and
* Even-power polynomial pseudo-division over `MvPolynomial (Fin n) ℝ`.

Main theorem:
* `exists_elim_iff`: For any finite system of polynomial equations `G : I → MvPolynomial (Fin n) ℝ`
  and inequation `q : MvPolynomial (Fin n) ℝ`, satisfiability in any real closed field `K`
  extending `ℝ` is equivalent to satisfiability in `ℝ`.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial

noncomputable section

/-! ## Signs and Quantifier-Free Sign Formulas -/

/-- Three-valued sign of an element in a linearly ordered ring. -/
inductive Sign
  | neg
  | zero
  | pos
  deriving DecidableEq, Repr

namespace Sign

def flip : Sign → Sign
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

def isOpposite : Sign → Sign → Bool
  | .neg, .pos => true
  | .pos, .neg => true
  | _, _ => false

/-- Combine endpoint signs of a strictly monotone polynomial on an interval with no interior root. -/
def intervalSign (sL sR : Sign) : Sign :=
  if sL != .zero then sL else sR

end Sign

/-- Sign of `x` in any linearly ordered type with `0`. -/
def signOf {K : Type*} [LinearOrder K] [Zero K] (x : K) : Sign :=
  if x < 0 then .neg else if x = 0 then .zero else .pos

lemma signOf_eq_neg {K : Type*} [LinearOrder K] [Zero K] {x : K} :
    signOf x = .neg ↔ x < 0 := by
  unfold signOf; split_ifs with h1 h2 <;> simp [h1]

lemma signOf_eq_zero {K : Type*} [LinearOrder K] [Zero K] {x : K} :
    signOf x = .zero ↔ x = 0 := by
  unfold signOf; split_ifs with h1 h2
  · simp [ne_of_lt h1]
  · simp [h2]
  · simp [h2]

lemma signOf_eq_pos {K : Type*} [LinearOrder K] [Zero K] {x : K} :
    signOf x = .pos ↔ 0 < x := by
  unfold signOf; split_ifs with h1 h2
  · simp [not_lt_of_gt h1]
  · simp [h2]
  · have : 0 < x := lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm h2)
    simp [this]

lemma signOf_mul_pos_left {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {c x : K} (hc : 0 < c) : signOf (c * x) = signOf x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [signOf_eq_neg.mpr (mul_neg_of_pos_of_neg hc h), signOf_eq_neg.mpr h]
  · rw [mul_zero]
  · rw [signOf_eq_pos.mpr (mul_pos hc h), signOf_eq_pos.mpr h]

lemma signOf_neg {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) :
    signOf (-x) = (signOf x).flip := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [signOf_eq_neg.mpr h, Sign.flip, signOf_eq_pos.mpr (neg_pos.mpr h)]
  · rw [neg_zero, signOf_eq_zero.mpr rfl, Sign.flip]
  · rw [signOf_eq_pos.mpr h, Sign.flip, signOf_eq_neg.mpr (neg_lt_zero.mpr h)]

/-- Quantifier-free polynomial sign formulas in `n` variables over `ℝ`. -/
inductive SignFormula (n : ℕ)
  | tt
  | ff
  | atom (p : MvPolynomial (Fin n) ℝ) (s : Sign)
  | and (φ ψ : SignFormula n)
  | or (φ ψ : SignFormula n)

namespace SignFormula

def eval {n : ℕ} {K : Type*} [Field K] [IsRealClosed K] [Algebra ℝ K]
    (a : Fin n → K) : SignFormula n → Prop
  | .tt => True
  | .ff => False
  | .atom p s =>
      letI : LinearOrder K := realClosedLinearOrder K
      signOf (MvPolynomial.aeval a p) = s
  | .and φ ψ => φ.eval a ∧ ψ.eval a
  | .or φ ψ => φ.eval a ∨ ψ.eval a

def bigOr {n : ℕ} : List (SignFormula n) → SignFormula n
  | [] => .ff
  | φ :: rest => .or φ (bigOr rest)

lemma eval_bigOr {n : ℕ} {K : Type*} [Field K] [IsRealClosed K] [Algebra ℝ K]
    (a : Fin n → K) (L : List (SignFormula n)) :
    (bigOr L).eval a ↔ ∃ φ ∈ L, φ.eval a := by
  induction L with
  | nil => simp [bigOr, eval]
  | cons φ rest ih => simp [bigOr, eval, ih]

/-- Zero-variable sign formulas have identical truth values in `ℝ` and in every real closed
extension `K` of `ℝ`. -/
theorem eval_zero_iff {K : Type*} [Field K] [IsRealClosed K] [Algebra ℝ K]
    (φ : SignFormula 0) :
    φ.eval (K := K) Fin.elim0 ↔ φ.eval (K := ℝ) Fin.elim0 := by
  induction φ with
  | tt => simp [eval]
  | ff => simp [eval]
  | and _ _ ih1 ih2 => simp [eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [eval, ih1, ih2]
  | atom p s =>
    simp only [eval]
    letI : LinearOrder K := realClosedLinearOrder K
    haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
    have hsm : StrictMono (algebraMap ℝ K) := algebraMap_strictMono K
    have hval : MvPolynomial.aeval (Fin.elim0 : Fin 0 → K) p =
        algebraMap ℝ K (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ) p) := by
      have hcomp : (MvPolynomial.aeval (Fin.elim0 : Fin 0 → K)) =
          (Algebra.ofId ℝ K).comp (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ)) := by
        apply MvPolynomial.algHom_ext; intro i; exact i.elim0
      exact AlgHom.congr_fun hcomp p
    rw [hval]
    have hsign_eq : signOf (algebraMap ℝ K (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ) p)) =
        signOf (MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ) p) := by
      set r := MvPolynomial.aeval (Fin.elim0 : Fin 0 → ℝ) p
      rcases lt_trichotomy r 0 with h | h | h
      · have hK : algebraMap ℝ K r < 0 := by rw [← map_zero (algebraMap ℝ K)]; exact hsm h
        rw [signOf_eq_neg.mpr hK, signOf_eq_neg.mpr h]
      · rw [h, map_zero, signOf_eq_zero.mpr rfl, signOf_eq_zero.mpr rfl]
      · have hK : 0 < algebraMap ℝ K r := by rw [← map_zero (algebraMap ℝ K)]; exact hsm h
        rw [signOf_eq_pos.mpr hK, signOf_eq_pos.mpr h]
    -- Also reconcile `realClosedLinearOrder ℝ` with standard `LinearOrder ℝ`
    have hreal_order : ∀ x : ℝ,
        @signOf ℝ (realClosedLinearOrder ℝ) _ x = signOf x := by
      intro x
      letI : LinearOrder ℝ := inferInstance
      have hle : ∀ u v : ℝ, (realClosedLinearOrder ℝ).le u v ↔ u ≤ v := fun u v => by
        change IsSquare (v - u) ↔ u ≤ v
        rw [← IsRealClosed.nonneg_iff_isSquare, sub_nonneg]
      rcases lt_trichotomy x 0 with h | rfl | h
      · have h' : (realClosedLinearOrder ℝ).lt x 0 :=
          @lt_of_le_of_ne ℝ (realClosedLinearOrder ℝ).toPartialOrder _ _ ((hle x 0).mpr h.le) h.ne
        rw [(@signOf_eq_neg ℝ (realClosedLinearOrder ℝ) _ x).mpr h', signOf_eq_neg.mpr h]
      · rw [(@signOf_eq_zero ℝ (realClosedLinearOrder ℝ) _ 0).mpr rfl, signOf_eq_zero.mpr rfl]
      · have h' : (realClosedLinearOrder ℝ).lt 0 x :=
          @lt_of_le_of_ne ℝ (realClosedLinearOrder ℝ).toPartialOrder _ _ ((hle 0 x).mpr h.le) h.ne
        rw [(@signOf_eq_pos ℝ (realClosedLinearOrder ℝ) _ x).mpr h', signOf_eq_pos.mpr h]
    rw [hsign_eq, hreal_order]

end SignFormula

/-! ## Even-Power Polynomial Pseudo-Division over Any Commutative Ring -/

section PseudoDiv

variable {R : Type*} [CommRing R]

/-- Single step of pseudo-division of `f` by `g` with bound `k` on `f.natDegree`:
produces `(e, u, r)` with `C (g.leadingCoeff ^ e) * f = u * g + r` and `r.natDegree < g.natDegree`
(or `r = 0`). -/
def pseudoDivAux (g : R[X]) : ℕ → R[X] → ℕ × R[X] × R[X]
  | 0, f => (0, 0, f)
  | k + 1, f =>
    if h : g.natDegree ≤ f.natDegree then
      let d := f.natDegree - g.natDegree
      let c := f.leadingCoeff
      let f' := C g.leadingCoeff * f - C c * X ^ d * g
      let (e, u, r) := pseudoDivAux g k f'
      (e + 1, C (g.leadingCoeff ^ e) * (C c * X ^ d) + u, r)
    else
      (0, 0, f)

lemma pseudoDivAux_spec (g : R[X]) (hg : 0 < g.natDegree) :
    ∀ (k : ℕ) (f : R[X]), f.natDegree < g.natDegree + k →
      let res := pseudoDivAux g k f
      C (g.leadingCoeff ^ res.1) * f = res.2.1 * g + res.2.2 ∧
      (res.2.2 = 0 ∨ res.2.2.natDegree < g.natDegree) := by
  intro k
  induction k with
  | zero =>
    intro f hf
    refine ⟨by simp [pseudoDivAux], Or.inr (by simp [pseudoDivAux]; omega)⟩
  | succ k ih =>
    intro f hf
    dsimp only [pseudoDivAux]
    split_ifs with h
    · set d := f.natDegree - g.natDegree
      set c := f.leadingCoeff
      set f' := C g.leadingCoeff * f - C c * X ^ d * g
      have hf'_deg : f'.natDegree < g.natDegree + k := by
        by_cases hf'0 : f' = 0
        · rw [hf'0, natDegree_zero]; omega
        · have hle : f'.natDegree ≤ f.natDegree := by
            have h1 : (C g.leadingCoeff * f).natDegree ≤ f.natDegree := natDegree_C_mul_le _ _
            have h2 : (C c * X ^ d * g).natDegree ≤ f.natDegree :=
              calc (C c * X ^ d * g).natDegree ≤ (C c * X ^ d).natDegree + g.natDegree := natDegree_mul_le
                _ ≤ d + g.natDegree := by have := natDegree_C_mul_X_pow_le c d; omega
                _ = f.natDegree := by omega
            exact (natDegree_sub_le_of_le h1 h2).trans (max_self _).le
          have htop : f'.coeff f.natDegree = 0 := by
            simp only [f', coeff_sub, coeff_C_mul, mul_assoc, coeff_X_pow_mul']
            have hdg : f.natDegree - d = g.natDegree := by omega
            have hle_d : d ≤ f.natDegree := by omega
            simp only [hle_d, ↓reduceIte, hdg, leadingCoeff, c]
            ring
          have hlt : f'.natDegree < f.natDegree := by
            by_contra! hge
            have heq : f'.natDegree = f.natDegree := le_antisymm hle hge
            exact leadingCoeff_ne_zero.mpr hf'0 (by rw [leadingCoeff, heq]; exact htop)
          omega
      obtain ⟨heq, hdeg⟩ := ih f' hf'_deg
      refine ⟨?_, hdeg⟩
      dsimp only
      rw [pow_succ, map_mul, mul_assoc]
      have hstep : C g.leadingCoeff * f = C c * X ^ d * g + f' := by simp only [f']; ring
      rw [hstep, mul_add, heq]
      ring
    · refine ⟨by simp, Or.inr (lt_of_not_ge h)⟩

/-- Even-power pseudo-remainder `evenPseudoRem f g`:
satisfies `C (g.leadingCoeff ^ (2 * e)) * f = u * g + evenPseudoRem f g` for some `e, u`,
and `evenPseudoRem f g = 0 ∨ (evenPseudoRem f g).natDegree < g.natDegree`. -/
def evenPseudoRem (f g : R[X]) : R[X] :=
  let res := pseudoDivAux g (f.natDegree + 1) f
  C (g.leadingCoeff ^ res.1) * res.2.2

lemma evenPseudoRem_spec (f g : R[X]) (hg : 0 < g.natDegree) :
    (∃ (e : ℕ) (u : R[X]), C (g.leadingCoeff ^ (2 * e)) * f = u * g + evenPseudoRem f g) ∧
    (evenPseudoRem f g = 0 ∨ (evenPseudoRem f g).natDegree < g.natDegree) := by
  have hlt : f.natDegree < g.natDegree + (f.natDegree + 1) := by omega
  obtain ⟨heq, hdeg⟩ := pseudoDivAux_spec g hg (f.natDegree + 1) f hlt
  set res := pseudoDivAux g (f.natDegree + 1) f
  refine ⟨⟨res.1, C (g.leadingCoeff ^ res.1) * res.2.1, ?_⟩, ?_⟩
  · rw [two_mul, pow_add, map_mul, mul_assoc, heq, mul_add, ← mul_assoc]
    rfl
  · rcases hdeg with hr0 | hrdeg
    · left; change C (g.leadingCoeff ^ res.1) * res.2.2 = 0; rw [hr0, mul_zero]
    · right
      exact lt_of_le_of_lt (natDegree_C_mul_le _ _) hrdeg

/-- At any root `α` of `g.map φ` where `φ g.leadingCoeff ≠ 0`, `f.map φ` and
`(evenPseudoRem f g).map φ` have the EXACT same sign. -/
lemma signOf_eval_evenPseudoRem {K : Type*} [Field K] [IsRealClosed K]
    (φ : R →+* K) (f g : R[X]) (hg : 0 < g.natDegree) {α : K}
    (hlc : φ g.leadingCoeff ≠ 0) (hroot : (g.map φ).eval α = 0) :
    letI : LinearOrder K := realClosedLinearOrder K
    signOf ((f.map φ).eval α) = signOf (((evenPseudoRem f g).map φ).eval α) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  obtain ⟨⟨e, u, hid⟩, _⟩ := evenPseudoRem_spec f g hg
  have hmap := congrArg (fun p => (p.map φ).eval α) hid
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_C, Polynomial.map_pow,
    map_pow, eval_mul, eval_add, eval_C, eval_pow, hroot, mul_zero, zero_add] at hmap
  have hpos : 0 < (φ g.leadingCoeff) ^ (2 * e) := by
    rw [pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hlc) e
  rw [← signOf_mul_pos_left hpos, hmap]

end PseudoDiv

/-! ## Root Lists, Sample Points, and Sign Tables over a Real Closed Field -/

section SignTables

variable {K : Type*} [Field K] [IsRealClosed K]

/-- Sample points of a strictly sorted list `rs : List K`: one point in every open interval
and every root itself. -/
def samplePointsAux : List K → List K
  | [] => []
  | [r] => [r, r + 1]
  | r₁ :: r₂ :: rest => r₁ :: ((r₁ + r₂) / 2) :: samplePointsAux (r₂ :: rest)

def samplePoints (rs : List K) : List K :=
  match rs with
  | [] => [0]
  | r :: rest => (r - 1) :: samplePointsAux (r :: rest)

/-- The sign table of a list of univariate polynomials `L` at a root list `rs`. -/
def signTable (L : List K[X]) (rs : List K) : List (List Sign) :=
  letI : LinearOrder K := realClosedLinearOrder K
  (samplePoints rs).map (fun t => L.map (fun p => signOf (p.eval t)))

/-- Predicate saying `rs` is the strictly sorted list of all distinct roots of nonzero
polynomials in `L`. -/
def IsRootList (L : List K[X]) (rs : List K) : Prop :=
  letI : LinearOrder K := realClosedLinearOrder K
  rs.Pairwise (· < ·) ∧ ∀ x : K, x ∈ rs ↔ ∃ p ∈ L, p ≠ 0 ∧ p.eval x = 0

lemma exists_isRootList (L : List K[X]) : ∃ rs : List K, IsRootList L rs := by
  letI : LinearOrder K := realClosedLinearOrder K
  classical
  have hmemS_aux : ∀ (M : List K[X]) (x : K),
      x ∈ M.foldr (fun p acc => if p = 0 then acc else p.roots.toFinset ∪ acc) ∅ ↔
        ∃ p ∈ M, p ≠ 0 ∧ p.eval x = 0 := by
    intro M x
    induction M with
    | nil => simp
    | cons p rest ih =>
      simp only [List.foldr_cons]
      split_ifs with hp
      · rw [ih]
        constructor
        · rintro ⟨q, hq, hq0, hqx⟩; exact ⟨q, List.mem_cons_of_mem p hq, hq0, hqx⟩
        · rintro ⟨q, hq, hq0, hqx⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact False.elim (hq0 hp)
          · exact ⟨q, hq', hq0, hqx⟩
      · simp only [Finset.mem_union, Multiset.mem_toFinset, mem_roots hp, IsRoot.def, ih]
        constructor
        · rintro (hpx | ⟨q, hq, hq0, hqx⟩)
          · exact ⟨p, List.mem_cons_self, hp, hpx⟩
          · exact ⟨q, List.mem_cons_of_mem p hq, hq0, hqx⟩
        · rintro ⟨q, hq, hq0, hqx⟩
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact Or.inl hqx
          · exact Or.inr ⟨q, hq', hq0, hqx⟩
  let S : Finset K := L.foldr (fun p acc => if p = 0 then acc else p.roots.toFinset ∪ acc) ∅
  have hmemS : ∀ x : K, x ∈ S ↔ ∃ p ∈ L, p ≠ 0 ∧ p.eval x = 0 := hmemS_aux L
  refine ⟨S.sort (· ≤ ·), ?_, ?_⟩
  · have hnd := S.sort_nodup (· ≤ ·)
    have hsorted := S.pairwise_sort (· ≤ ·)
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hsorted i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij (Fin.mk.inj ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)))
  · intro x
    rw [Finset.mem_sort, hmemS]

/-- Key constancy property: if `f` has no root strictly between `u` and `v` and neither `u` nor `v`
is a root, then `signOf (f.eval u) = signOf (f.eval v)`. -/
lemma signOf_eval_eq_of_no_root (f : K[X]) {u v : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    u < v → (∀ x : K, u ≤ x → x ≤ v → f.eval x ≠ 0) →
    signOf (f.eval u) = signOf (f.eval v) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro huv hno
  have hu := hno u le_rfl huv.le
  have hv := hno v huv.le le_rfl
  by_contra hne
  have hneg : f.eval u * f.eval v < 0 := by
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · exfalso; exact hne (by rw [signOf_eq_neg.mpr hu', signOf_eq_neg.mpr hv'])
    · exact mul_neg_of_neg_of_pos hu' hv'
    · exact mul_neg_of_pos_of_neg hu' hv'
    · exfalso; exact hne (by rw [signOf_eq_pos.mpr hu', signOf_eq_pos.mpr hv'])
  obtain ⟨c, huc, hcv, hc0⟩ := exists_isRoot_of_sign_change f huv hneg
  exact hno c huc.le hcv.le hc0

/-- Every point `t : K` has the same sign vector on `L` as some sample point of `rs`. -/
lemma exists_samplePoint_same_signs {L : List K[X]} {rs : List K} (hrs : IsRootList L rs) (t : K) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ s ∈ samplePoints rs, L.map (fun p => signOf (p.eval t)) = L.map (fun p => signOf (p.eval s)) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  have hsame : ∀ s : K, (∀ r ∈ rs, (t < r ∧ s < r) ∨ (r < t ∧ r < s) ∨ (t = r ∧ s = r)) →
      L.map (fun p => signOf (p.eval t)) = L.map (fun p => signOf (p.eval s)) := by
    intro s hrel
    refine List.map_congr_left fun p hp => ?_
    by_cases hp0 : p = 0
    · simp [hp0]
    · by_cases hts : t = s
      · rw [hts]
      · rcases lt_or_gt_of_ne hts with hlt | hlt
        · apply signOf_eval_eq_of_no_root p hlt
          intro x htx hxs hpx
          have hxrs : x ∈ rs := hrs.2 x |>.mpr ⟨p, hp, hp0, hpx⟩
          rcases hrel x hxrs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact not_lt_of_ge hxs h2
          · exact not_lt_of_ge htx h1
          · exact hlt.ne (h1.trans h2.symm)
        · symm
          apply signOf_eval_eq_of_no_root p hlt
          intro x hsx hxt hpx
          have hxrs : x ∈ rs := hrs.2 x |>.mpr ⟨p, hp, hp0, hpx⟩
          rcases hrel x hxrs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact not_lt_of_ge hxt h1
          · exact not_lt_of_ge hsx h2
          · exact hlt.ne (h2.trans h1.symm)
  -- Locate `t` relative to the sorted list `rs`
  have haux : ∀ (l : List K), l.Pairwise (· < ·) →
      (∀ r ∈ l, r ≤ t) ∨ (∃ r ∈ l, t < r) := by
    intro l _
    by_cases h : ∃ r ∈ l, t < r
    · exact Or.inr h
    · push Not at h; exact Or.inl h
  cases rs with
  | nil =>
    refine ⟨0, by simp [samplePoints], hsame 0 (fun r hr => False.elim (List.not_mem_nil hr))⟩
  | cons r₀ rest =>
    have hpw : (r₀ :: rest).Pairwise (· < ·) := hrs.1
    by_cases ht0 : t < r₀
    · refine ⟨r₀ - 1, by simp [samplePoints], hsame (r₀ - 1) fun r hr => ?_⟩
      left
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨ht0, by linarith⟩
      · have hlt := (List.pairwise_cons.mp hpw).1 r hr'
        exact ⟨lt_trans ht0 hlt, by linarith⟩
    · -- `r₀ ≤ t`: walk along `r₀ :: rest` by induction
      have hwalk : ∀ (a : K) (tl : List K), (a :: tl).Pairwise (· < ·) → a ≤ t →
          ∃ s ∈ samplePointsAux (a :: tl),
            ∀ r ∈ a :: tl, (t < r ∧ s < r) ∨ (r < t ∧ r < s) ∨ (t = r ∧ s = r) := by
        intro a tl
        induction tl generalizing a with
        | nil =>
          intro _ hat
          rcases eq_or_lt_of_le hat with rfl | hlt
          · exact ⟨a, by simp [samplePointsAux], fun r hr => by
              rw [List.mem_singleton.mp hr]; exact Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
          · exact ⟨a + 1, by simp [samplePointsAux], fun r hr => by
              rw [List.mem_singleton.mp hr]; exact Or.inr (Or.inl ⟨hlt, by linarith⟩)⟩
        | cons b tl' ih =>
          intro hpw' hat
          have hab : a < b := (List.pairwise_cons.mp hpw').1 b List.mem_cons_self
          have hpw_tl : (b :: tl').Pairwise (· < ·) := (List.pairwise_cons.mp hpw').2
          rcases eq_or_lt_of_le hat with rfl | hlt_a
          · refine ⟨a, by simp [samplePointsAux], fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
            · have := (List.pairwise_cons.mp hpw').1 r hr'
              exact Or.inl ⟨this, this⟩
          · by_cases htb : t < b
            · refine ⟨(a + b) / 2, by simp [samplePointsAux], fun r hr => ?_⟩
              rcases List.mem_cons.mp hr with rfl | hr'
              · exact Or.inr (Or.inl ⟨hlt_a, by linarith⟩)
              · rcases List.mem_cons.mp hr' with rfl | hr''
                · exact Or.inl ⟨htb, by linarith⟩
                · have hb_lt := (List.pairwise_cons.mp hpw_tl).1 r hr''
                  exact Or.inl ⟨lt_trans htb hb_lt, by linarith⟩
            · obtain ⟨s, hs_mem, hs_rel⟩ := ih b hpw_tl (le_of_not_gt htb)
              refine ⟨s, by simp [samplePointsAux, hs_mem], fun r hr => ?_⟩
              rcases List.mem_cons.mp hr with rfl | hr'
              · have hbs : b ≤ s := by
                  rcases hs_rel b List.mem_cons_self with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact False.elim (htb h1)
                  · exact h2.le
                  · exact h2.ge
                exact Or.inr (Or.inl ⟨hlt_a, lt_of_lt_of_le hab hbs⟩)
              · exact hs_rel r hr'
      obtain ⟨s, hs_mem, hs_rel⟩ := hwalk r₀ rest hpw (le_of_not_gt ht0)
      exact ⟨s, by simp [samplePoints, hs_mem], hsame s hs_rel⟩

/-- **Sign-table characterization of existential satisfiability:**
There exists `t : K` realizing sign vector `σ` on `L` iff `σ` appears in `signTable L rs`. -/
lemma exists_signs_iff_mem_signTable {L : List K[X]} {rs : List K} (hrs : IsRootList L rs)
    (σ : List Sign) :
    letI : LinearOrder K := realClosedLinearOrder K
    (∃ t : K, L.map (fun p => signOf (p.eval t)) = σ) ↔ σ ∈ signTable L rs := by
  letI : LinearOrder K := realClosedLinearOrder K
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨s, hs, heq⟩ := exists_samplePoint_same_signs hrs t
    rw [heq]
    exact List.mem_map.mpr ⟨s, hs, rfl⟩
  · intro hmem
    obtain ⟨s, _, rfl⟩ := List.mem_map.mp hmem
    exact ⟨s, rfl⟩

/-! ## Sign of a Polynomial at `-∞` and `+∞` -/

lemma eval_sign_at_large_pos (p : K[X]) (hp : p ≠ 0) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ M : K, ∀ x : K, M < x → signOf (p.eval x) = signOf p.leadingCoeff := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  -- Bound the tail by `C := 1 + ∑_{i < d} |p.coeff i| / |p.leadingCoeff|`
  let d := p.natDegree
  have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have hlc_abs : 0 < |p.leadingCoeff| := abs_pos.mpr hlc
  let B : K := 1 + (∑ i ∈ Finset.range d, |p.coeff i|) / |p.leadingCoeff|
  refine ⟨B, fun x hx => ?_⟩
  have hx1 : 1 < x := by
    have hnn : 0 ≤ (∑ i ∈ Finset.range d, |p.coeff i|) / |p.leadingCoeff| :=
      div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) hlc_abs.le
    linarith
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  -- Decompose `p.eval x = p.leadingCoeff * x^d + ∑_{i < d} p.coeff i * x^i`
  have heval : p.eval x = p.leadingCoeff * x ^ d + ∑ i ∈ Finset.range d, p.coeff i * x ^ i := by
    rw [eval_eq_sum_range, Finset.sum_range_succ, leadingCoeff, add_comm]
  by_cases hd0 : d = 0
  · have : p.eval x = p.leadingCoeff := by simpa [hd0] using heval
    rw [this]
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have htail_abs : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| ≤
        (∑ i ∈ Finset.range d, |p.coeff i|) * x ^ (d - 1) := by
      calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
          ≤ ∑ i ∈ Finset.range d, |p.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range d, |p.coeff i| * x ^ i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [abs_mul, abs_of_pos (pow_pos hx0 i)]
        _ ≤ ∑ i ∈ Finset.range d, |p.coeff i| * x ^ (d - 1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          have hid : i ≤ d - 1 := by have := Finset.mem_range.mp hi; omega
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1.le hid) (abs_nonneg _)
        _ = (∑ i ∈ Finset.range d, |p.coeff i|) * x ^ (d - 1) := (Finset.sum_mul _ _ _).symm
    have hdom : |∑ i ∈ Finset.range d, p.coeff i * x ^ i| < |p.leadingCoeff| * x ^ d := by
      have hxB : (∑ i ∈ Finset.range d, |p.coeff i|) / |p.leadingCoeff| < x := by linarith
      have hmul : ∑ i ∈ Finset.range d, |p.coeff i| < |p.leadingCoeff| * x := by
        rwa [div_lt_iff₀ hlc_abs, mul_comm] at hxB
      have hpow_pos : 0 < x ^ (d - 1) := pow_pos hx0 (d - 1)
      calc |∑ i ∈ Finset.range d, p.coeff i * x ^ i|
          ≤ (∑ i ∈ Finset.range d, |p.coeff i|) * x ^ (d - 1) := htail_abs
        _ < (|p.leadingCoeff| * x) * x ^ (d - 1) := mul_lt_mul_of_pos_right hmul hpow_pos
        _ = |p.leadingCoeff| * x ^ d := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hd1]
    rcases lt_or_gt_of_ne hlc with hneg | hpos
    · have hval_neg : p.eval x < 0 := by
        rw [heval]
        have habs := abs_lt.mp hdom
        rw [abs_of_neg hneg] at habs
        linarith [habs.2]
      rw [signOf_eq_neg.mpr hval_neg, signOf_eq_neg.mpr hneg]
    · have hval_pos : 0 < p.eval x := by
        rw [heval]
        have habs := abs_lt.mp hdom
        rw [abs_of_pos hpos] at habs
        linarith [habs.1]
      rw [signOf_eq_pos.mpr hval_pos, signOf_eq_pos.mpr hpos]

lemma eval_sign_at_large_neg (p : K[X]) (hp : p ≠ 0) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ M : K, ∀ x : K, x < M →
      signOf (p.eval x) = if Even p.natDegree then signOf p.leadingCoeff else (signOf p.leadingCoeff).flip := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  let q : K[X] := p.comp (-X)
  have hq_eval : ∀ x : K, q.eval x = p.eval (-x) := fun x => by simp [q]
  have hq0 : q ≠ 0 := by
    intro h0
    have hcomp : q.comp (-X) = p := by simp [q, Polynomial.comp_assoc]
    rw [h0, zero_comp] at hcomp
    exact hp hcomp.symm
  have hq_deg : q.natDegree = p.natDegree := by
    have h1 : q.natDegree ≤ p.natDegree := by
      calc q.natDegree ≤ p.natDegree * (-X : K[X]).natDegree := natDegree_comp_le
        _ = p.natDegree := by simp
    have h2 : p.natDegree ≤ q.natDegree := by
      have hcomp : q.comp (-X) = p := by simp [q, Polynomial.comp_assoc]
      calc p.natDegree = (q.comp (-X)).natDegree := by rw [hcomp]
        _ ≤ q.natDegree * (-X : K[X]).natDegree := natDegree_comp_le
        _ = q.natDegree := by simp
    exact le_antisymm h1 h2
  have hq_lc : q.leadingCoeff = (-1) ^ p.natDegree * p.leadingCoeff := by
    rw [leadingCoeff, hq_deg]
    have hq_sum : q = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * (-1) ^ i) * X ^ i := by
      calc q = (∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i).comp (-X) := by
            rw [← p.as_sum_range_C_mul_X_pow]
        _ = ∑ i ∈ Finset.range (p.natDegree + 1), (C (p.coeff i) * X ^ i).comp (-X) :=
            Polynomial.sum_comp _ _ _
        _ = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i * (-1) ^ i) * X ^ i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
              show (-X : K[X]) = C (-1) * X by simp, mul_pow, ← mul_assoc, ← C_pow, ← C_mul]
    have hq_coeff : q.coeff p.natDegree =
        ∑ i ∈ Finset.range (p.natDegree + 1), (C (p.coeff i * (-1) ^ i) * X ^ i).coeff p.natDegree := by
      rw [hq_sum]
      exact map_sum (Polynomial.lcoeff K p.natDegree) _ _
    rw [hq_coeff]
    simp only [coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_self _)), leadingCoeff, mul_comm]
  obtain ⟨M, hM⟩ := eval_sign_at_large_pos q hq0
  refine ⟨-M, fun x hx => ?_⟩
  have hnx : M < -x := by linarith
  have hs := hM (-x) hnx
  rw [hq_eval, neg_neg, hq_lc] at hs
  rw [hs]
  rcases Nat.even_or_odd p.natDegree with hev | hodd
  · rw [if_pos hev, hev.neg_one_pow, one_mul]
  · rw [if_neg (Nat.not_even_iff_odd.mpr hodd), hodd.neg_one_pow, neg_one_mul, signOf_neg]

end SignTables

end
end CRNT.RatioClosure.RealClosed
