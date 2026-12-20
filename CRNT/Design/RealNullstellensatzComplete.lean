import CRNT.Design.CohenHormanderMain
import CRNT.Design.Hilbert17
import CRNT.Design.RationalSpecialization

/-!
# Unrestricted Real Nullstellensatz, Hilbert's 17th Problem, and Unconditional Finite Ratio-Closure Completeness

Assembles the Cohen–Hörmander sign-table recursion (`exists_signTable_cover`) from
`CRNT.Design.CohenHormanderMain` to prove quantifier elimination over every real closed field
extending `ℝ`, and deduces unconditionally (with zero `sorry`s and only standard Mathlib axioms):

* `transfer_unconditional`: Artin–Lang homomorphism transfer for all finite `U, I`.
* `realNullstellensatz_unconditional`: the unrestricted finite real Nullstellensatz for all finite `U, I`.
* `hilbert17_unconditional`: Hilbert's 17th problem (`p ≥ 0` on `ℝ^V` implies `p * d²` is a sum of squares).
* `branchTransfer_unconditional`: `BranchTransfer U` for every finite `U`.
* `ratio_certificate_complete_unconditional`: unconditional finite polynomial certificate completeness
  for positive monomial ratio robustness in every chemical reaction network.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial

noncomputable section

/-! ## Permutation Helpers for `RealizesTable` -/

section PermHelpers

variable {K : Type*} [Field K] [IsRealClosed K]

private lemma realizesTable_moveToFront {L : List K[X]} {T : List (List Sign)}
    (hT : RealizesTable L T) {idx : ℕ} (hidx : idx < L.length) :
    RealizesTable (moveToFront idx L) (T.map (moveToFront idx)) := by
  letI : LinearOrder K := realClosedLinearOrder K
  obtain ⟨rs, hrs, rfl⟩ := hT
  have hmem : ∀ p, p ∈ moveToFront idx L ↔ p ∈ L := by
    intro p
    simp only [moveToFront, List.getElem?_eq_getElem hidx, List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | h | h)
      · exact List.getElem_mem hidx
      · exact List.mem_of_mem_take h
      · exact List.mem_of_mem_drop h
    · intro hp
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
      rcases lt_trichotomy j idx with hlt | rfl | hgt
      · right; left
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hlt, hj], by simp⟩
      · left; rfl
      · right; right
        rw [List.mem_iff_getElem]
        exact ⟨j - (idx + 1), by simp; omega, by simp; congr 1; omega⟩
  refine ⟨rs, ⟨hrs.1, fun x => (hrs.2 x).trans (by simp only [hmem])⟩, ?_⟩
  simp only [signTable, List.map_map, Function.comp_def]
  refine List.map_congr_left fun t _ => ?_
  simp only [moveToFront, List.getElem?_map, List.getElem?_eq_getElem hidx, Option.map_some,
    List.map_cons, List.map_append, List.map_take, List.map_drop]

private lemma realizesTable_moveFromFront {L : List K[X]} {T : List (List Sign)}
    (hT : RealizesTable L T) {idx : ℕ} (hidx : idx < L.length) :
    RealizesTable (moveFromFront idx L) (T.map (moveFromFront idx)) := by
  letI : LinearOrder K := realClosedLinearOrder K
  obtain ⟨rs, hrs, rfl⟩ := hT
  cases L with
  | nil => simp at hidx
  | cons a rest =>
    have hmem : ∀ p, p ∈ moveFromFront idx (a :: rest) ↔ p ∈ a :: rest := by
      intro p
      simp only [moveFromFront, List.mem_append, List.mem_cons]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inr (List.mem_of_mem_take h)
        · exact Or.inl rfl
        · exact Or.inr (List.mem_of_mem_drop h)
      · rintro (rfl | h)
        · exact Or.inr (Or.inl rfl)
        · have hsp := (List.take_append_drop idx rest).symm
          rw [hsp, List.mem_append] at h
          rcases h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (Or.inr h2)
    refine ⟨rs, ⟨hrs.1, fun x => (hrs.2 x).trans (by simp only [hmem])⟩, ?_⟩
    simp only [signTable, List.map_map, Function.comp_def]
    refine List.map_congr_left fun t _ => ?_
    simp only [moveFromFront, List.map_cons, List.map_append, List.map_take, List.map_drop]

private lemma moveFromFront_moveToFront {α : Type*} {l : List α} {idx : ℕ} (hidx : idx < l.length) :
    moveFromFront idx (moveToFront idx l) = l := by
  simp only [moveToFront, List.getElem?_eq_getElem hidx, moveFromFront]
  have h1 : (l.take idx ++ l.drop (idx + 1)).take idx = l.take idx := by
    rw [List.take_append_of_le_length (by simp; omega), List.take_take, min_self]
  have h2 : (l.take idx ++ l.drop (idx + 1)).drop idx = l.drop (idx + 1) := by
    rw [List.drop_append_of_le_length (by simp; omega)]
    have hlen : (l.take idx).length = idx := by simp; omega
    simp [hlen]
  rw [h1, h2]
  have hcons : l[idx] :: l.drop (idx + 1) = l.drop idx := (List.cons_getElem_drop_succ (h := hidx))
  rw [hcons, List.take_append_drop]

private lemma moveToFront_swap01 {α : Type*} (a b : α) (rest : List α) :
    moveToFront 1 (a :: b :: rest) = b :: a :: rest := by
  simp [moveToFront]

end PermHelpers

/-! ## Measure and Recursive Sign-Table Cover -/

section Cover

variable {n : ℕ}

abbrev ParamPoly (n : ℕ) := Polynomial (MvPolynomial (Fin n) ℝ)

def maxDeg (L : List (ParamPoly n)) : ℕ :=
  L.foldr (fun p acc => max p.natDegree acc) 0

def countMaxDeg (L : List (ParamPoly n)) : ℕ :=
  (L.filter (fun p => decide (p.natDegree = maxDeg L))).length

def sumDeg (L : List (ParamPoly n)) : ℕ :=
  L.foldr (fun p acc => p.natDegree + acc) 0

lemma natDegree_le_maxDeg {L : List (ParamPoly n)} {p : ParamPoly n} (hp : p ∈ L) :
    p.natDegree ≤ maxDeg L := by
  induction L with
  | nil => exact False.elim (List.not_mem_nil hp)
  | cons q rest ih =>
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact le_max_left _ _
    · exact le_trans (ih hp') (le_max_right _ _)

lemma maxDeg_le_iff {L : List (ParamPoly n)} {d : ℕ} :
    maxDeg L ≤ d ↔ ∀ p ∈ L, p.natDegree ≤ d := by
  induction L with
  | nil => simp [maxDeg]
  | cons q rest ih =>
    simp only [maxDeg, List.foldr_cons, max_le_iff, List.mem_cons, forall_eq_or_imp]
    exact and_congr_right fun _ => ih

/-- A finite list of `(formula, signTable)` pairs covers `L` over every real closed field `K ⊇ ℝ`
under an extra precondition `Guard` on `a : Fin n → K`. -/
def IsTableCover (Guard : ∀ (K : Type) [Field K] [IsRealClosed K] [Algebra ℝ K], (Fin n → K) → Prop)
    (L : List (ParamPoly n)) (C : List (SignFormula n × List (List Sign))) : Prop :=
  ∀ (K : Type) [Field K] [IsRealClosed K] [Algebra ℝ K] (a : Fin n → K),
    Guard K a →
    (∃ e ∈ C, e.1.eval a) ∧
    (∀ e ∈ C, e.1.eval a → RealizesTable (L.map (Polynomial.map (MvPolynomial.aeval a).toRingHom)) e.2)

/-- Base case: every polynomial in `L` has `natDegree = 0` (constant in `X`). -/
private def constCoverAux : List (ParamPoly n) → List (SignFormula n × List Sign)
  | [] => [(.tt, [])]
  | p :: rest =>
      let prev := constCoverAux rest
      ([Sign.neg, Sign.zero, Sign.pos].flatMap fun s =>
        prev.map fun (φ, row) => (.and (.atom (p.coeff 0) s) φ, s :: row))

private lemma constCover_isTableCover (L : List (ParamPoly n)) (hdeg0 : ∀ p ∈ L, p.natDegree = 0) :
    IsTableCover (fun _ _ _ _ _ => True) L
      ((constCoverAux L).map fun (φ, row) => (φ, [row])) := by
  have haux : ∀ (M : List (ParamPoly n)), (∀ p ∈ M, p.natDegree = 0) →
      ∀ (K : Type) [Field K] [IsRealClosed K] [Algebra ℝ K] (a : Fin n → K),
        (∃ e ∈ constCoverAux M, e.1.eval a) ∧
        (∀ e ∈ constCoverAux M, e.1.eval a →
          e.2 = M.map (fun p => @signOf K (realClosedLinearOrder K) _
            ((p.map (MvPolynomial.aeval a).toRingHom).eval 0))) := by
    intro M
    induction M with
    | nil =>
      intro _ K _ _ _ a
      exact ⟨⟨(.tt, []), List.mem_cons_self, trivial⟩,
        fun e he _ => by rw [List.mem_singleton.mp he]; rfl⟩
    | cons p rest ih =>
      intro hM K _ _ _ a
      letI : LinearOrder K := realClosedLinearOrder K
      have hp0 : p.natDegree = 0 := hM p List.mem_cons_self
      obtain ⟨⟨e₀, he₀, he₀_ev⟩, hrest⟩ :=
        ih (fun q hq => hM q (List.mem_cons_of_mem p hq)) K a
      let s₀ : Sign := signOf (MvPolynomial.aeval a (p.coeff 0))
      have hs₀_mem : s₀ ∈ [Sign.neg, Sign.zero, Sign.pos] := by cases s₀ <;> simp
      constructor
      · refine ⟨(.and (.atom (p.coeff 0) s₀) e₀.1, s₀ :: e₀.2), ?_, ⟨rfl, he₀_ev⟩⟩
        rw [constCoverAux, List.mem_flatMap]
        exact ⟨s₀, hs₀_mem, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
      · intro e he he_ev
        rw [constCoverAux, List.mem_flatMap] at he
        obtain ⟨s, _, he_map⟩ := he
        obtain ⟨e', he', rfl⟩ := List.mem_map.mp he_map
        rcases he_ev with ⟨hs_eq, he'_ev⟩
        have hrow := hrest e' he' he'_ev
        simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, hrow⟩
        have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero hp0
        rw [hpC, Polynomial.map_C, eval_C]
        exact hs_eq.symm
  intro K _ _ _ a _
  letI : LinearOrder K := realClosedLinearOrder K
  obtain ⟨⟨e₀, he₀, he₀_ev⟩, hsound⟩ := haux L hdeg0 K a
  refine ⟨⟨(e₀.1, [e₀.2]), List.mem_map.mpr ⟨e₀, he₀, rfl⟩, he₀_ev⟩, ?_⟩
  intro e he he_ev
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
  have hrow := hsound e' he' he_ev
  refine ⟨[], ⟨List.Pairwise.nil, fun x => ?_⟩, ?_⟩
  · simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro q hq hq0
    obtain ⟨p, hpL, rfl⟩ := List.mem_map.mp hq
    have hpC : p = C (p.coeff 0) := eq_C_of_natDegree_eq_zero (hdeg0 p hpL)
    rw [hpC, Polynomial.map_C, eval_C]
    intro h0
    exact hq0 (by rw [hpC, Polynomial.map_C, h0, map_zero])
  · simp only [signTable, samplePoints, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    rw [hrow, List.map_map]
    rfl

private lemma maxDeg_append (L₁ L₂ : List (ParamPoly n)) :
    maxDeg (L₁ ++ L₂) = max (maxDeg L₁) (maxDeg L₂) := by
  induction L₁ with
  | nil => simp [maxDeg]
  | cons q rest ih =>
    simp only [List.cons_append, maxDeg, List.foldr_cons] at ih ⊢
    rw [ih, max_assoc]

private lemma sumDeg_append (L₁ L₂ : List (ParamPoly n)) :
    sumDeg (L₁ ++ L₂) = sumDeg L₁ + sumDeg L₂ := by
  induction L₁ with
  | nil => simp [sumDeg]
  | cons q rest ih =>
    simp only [List.cons_append, sumDeg, List.foldr_cons] at ih ⊢
    omega

private lemma countMaxDeg_eq_filter (L : List (ParamPoly n)) :
    countMaxDeg L = (L.filter (fun p => decide (p.natDegree = maxDeg L))).length := rfl

private lemma natDegree_eraseLead_lt_of_pos {p : ParamPoly n} (hp : 0 < p.natDegree) :
    p.eraseLead.natDegree < p.natDegree := by
  have := eraseLead_natDegree_le p
  omega

private lemma map_eraseLead_eq_of_leadingCoeff_zero {K : Type*} [Field K]
    (φ : MvPolynomial (Fin n) ℝ →+* K) {q : ParamPoly n}
    (h0 : φ q.leadingCoeff = 0) :
    q.eraseLead.map φ = q.map φ := by
  have h := congrArg (Polynomial.map φ) (eraseLead_add_monomial_natDegree_leadingCoeff q)
  rw [Polynomial.map_add, Polynomial.map_monomial, h0, monomial_zero_right, add_zero] at h
  exact h

private lemma degOrder_eraseLead_replace (L₁ L₂ : List (ParamPoly n)) (q : ParamPoly n)
    (hq : 0 < q.natDegree) :
    let Lold := L₁ ++ q :: L₂
    let Lnew := L₁ ++ q.eraseLead :: L₂
    maxDeg Lnew < maxDeg Lold ∨ (maxDeg Lnew = maxDeg Lold ∧ countMaxDeg Lnew ≤ countMaxDeg Lold) := by
  intro Lold Lnew
  have hlt : q.eraseLead.natDegree < q.natDegree := natDegree_eraseLead_lt_of_pos hq
  have hle : maxDeg Lnew ≤ maxDeg Lold := by
    rw [maxDeg_le_iff]
    intro p hp
    simp only [Lnew, List.mem_append, List.mem_cons] at hp
    rcases hp with h1 | rfl | h2
    · exact natDegree_le_maxDeg (List.mem_append_left _ h1)
    · exact le_of_lt (lt_of_lt_of_le hlt (natDegree_le_maxDeg (List.mem_append_right _ List.mem_cons_self)))
    · exact natDegree_le_maxDeg (List.mem_append_right _ (List.mem_cons_of_mem _ h2))
  rcases lt_or_eq_of_le hle with hmax_lt | hmax_eq
  · exact Or.inl hmax_lt
  · right
    refine ⟨hmax_eq, ?_⟩
    simp only [countMaxDeg, hmax_eq, Lnew, Lold, List.filter_append, List.length_append,
      List.filter_cons]
    have hq_le : q.natDegree ≤ maxDeg (L₁ ++ q :: L₂) :=
      natDegree_le_maxDeg (List.mem_append_right _ List.mem_cons_self)
    have hne : decide (q.eraseLead.natDegree = maxDeg (L₁ ++ q :: L₂)) = false := by
      simp; omega
    rw [hne]
    by_cases hqeq : q.natDegree = maxDeg (L₁ ++ q :: L₂) <;> simp [hqeq]

/-- Leading-coefficient reduction: given any `L`, branches on `q.leadingCoeff = 0` vs `≠ 0`
for all `q ∈ L` with `0 < q.natDegree`, producing a finite cover of `L` once we have a cover
builder for lists whose positive-degree elements all have nonzero leading coefficients. -/
private lemma reduceLeading_cover (L : List (ParamPoly n))
    (hstep : ∀ L' : List (ParamPoly n),
      (maxDeg L' < maxDeg L ∨ (maxDeg L' = maxDeg L ∧ countMaxDeg L' ≤ countMaxDeg L)) →
      ∃ C, IsTableCover
        (fun K _ _ _ a => ∀ q ∈ L', 0 < q.natDegree → MvPolynomial.aeval a q.leadingCoeff ≠ 0) L' C) :
    ∃ C, IsTableCover (fun _ _ _ _ _ => True) L C := by
  have haux : ∀ (m : ℕ) (L_done L_todo : List (ParamPoly n)),
      sumDeg L_todo + L_todo.length ≤ m →
      (maxDeg (L_done ++ L_todo) < maxDeg L ∨
        (maxDeg (L_done ++ L_todo) = maxDeg L ∧ countMaxDeg (L_done ++ L_todo) ≤ countMaxDeg L)) →
      ∃ C, IsTableCover
        (fun K _ _ _ a => ∀ q ∈ L_done, 0 < q.natDegree → MvPolynomial.aeval a q.leadingCoeff ≠ 0)
        (L_done ++ L_todo) C := by
    intro m
    induction m with
    | zero =>
      intro L_done L_todo hm hord
      cases L_todo with
      | nil =>
        rw [List.append_nil] at hord ⊢
        exact hstep L_done hord
      | cons q rest => simp at hm
    | succ m ih =>
      intro L_done L_todo hm hord
      cases L_todo with
      | nil =>
        rw [List.append_nil] at hord ⊢
        exact hstep L_done hord
      | cons q rest =>
        by_cases hq0 : q.natDegree = 0
        · have hm' : sumDeg rest + rest.length ≤ m := by
            simp only [sumDeg, List.foldr_cons, List.length_cons] at hm ⊢; omega
          have hord' : maxDeg ((L_done ++ [q]) ++ rest) < maxDeg L ∨
              (maxDeg ((L_done ++ [q]) ++ rest) = maxDeg L ∧
                countMaxDeg ((L_done ++ [q]) ++ rest) ≤ countMaxDeg L) := by
            simpa [List.append_assoc] using hord
          obtain ⟨C, hC⟩ := ih (L_done ++ [q]) rest hm' hord'
          refine ⟨C, ?_⟩
          intro K _ _ _ a ha
          have ha' : ∀ r ∈ L_done ++ [q], 0 < r.natDegree → MvPolynomial.aeval a r.leadingCoeff ≠ 0 := by
            intro r hr hrpos
            rcases List.mem_append.mp hr with h1 | h2
            · exact ha r h1 hrpos
            · rw [List.mem_singleton.mp h2] at hrpos; omega
          simpa [List.append_assoc] using hC K a ha'
        · have hqpos : 0 < q.natDegree := Nat.pos_of_ne_zero hq0
          -- Branch 1: `q.leadingCoeff ≠ 0`
          have hm1 : sumDeg rest + rest.length ≤ m := by
            simp only [sumDeg, List.foldr_cons, List.length_cons] at hm ⊢; omega
          have hord1 : maxDeg ((L_done ++ [q]) ++ rest) < maxDeg L ∨
              (maxDeg ((L_done ++ [q]) ++ rest) = maxDeg L ∧
                countMaxDeg ((L_done ++ [q]) ++ rest) ≤ countMaxDeg L) := by
            simpa [List.append_assoc] using hord
          obtain ⟨C_nz, hC_nz⟩ := ih (L_done ++ [q]) rest hm1 hord1
          -- Branch 2: `q.leadingCoeff = 0`, replace `q` by `q.eraseLead`
          have hlt_deg : q.eraseLead.natDegree < q.natDegree := natDegree_eraseLead_lt_of_pos hqpos
          have hm2 : sumDeg (q.eraseLead :: rest) + (q.eraseLead :: rest).length ≤ m := by
            simp only [sumDeg, List.foldr_cons, List.length_cons] at hm ⊢; omega
          have hord2 : maxDeg (L_done ++ q.eraseLead :: rest) < maxDeg L ∨
              (maxDeg (L_done ++ q.eraseLead :: rest) = maxDeg L ∧
                countMaxDeg (L_done ++ q.eraseLead :: rest) ≤ countMaxDeg L) := by
            have hstep_ord := degOrder_eraseLead_replace L_done rest q hqpos
            rcases hstep_ord with hlt | ⟨heq, hle⟩
            · rcases hord with hlt' | ⟨heq', _⟩
              · exact Or.inl (lt_trans hlt hlt')
              · exact Or.inl (heq' ▸ hlt)
            · rcases hord with hlt' | ⟨heq', hle'⟩
              · exact Or.inl (heq ▸ hlt')
              · exact Or.inr ⟨heq.trans heq', le_trans hle hle'⟩
          obtain ⟨C_z, hC_z⟩ := ih L_done (q.eraseLead :: rest) hm2 hord2
          let φ_nz : SignFormula n := .or (.atom q.leadingCoeff .pos) (.atom q.leadingCoeff .neg)
          let φ_z : SignFormula n := .atom q.leadingCoeff .zero
          refine ⟨C_nz.map (fun e => (.and φ_nz e.1, e.2)) ++ C_z.map (fun e => (.and φ_z e.1, e.2)), ?_⟩
          intro K _ _ _ a ha
          letI : LinearOrder K := realClosedLinearOrder K
          haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
          have hφ_nz_iff : φ_nz.eval a ↔ MvPolynomial.aeval a q.leadingCoeff ≠ 0 := by
            simp only [φ_nz, SignFormula.eval, signOf_eq_pos, signOf_eq_neg]
            constructor
            · rintro (h | h) <;> linarith
            · intro hne
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inr hlt
              · exact Or.inl hgt
          have hφ_z_iff : φ_z.eval a ↔ MvPolynomial.aeval a q.leadingCoeff = 0 := by
            simp only [φ_z, SignFormula.eval, signOf_eq_zero]
          constructor
          · by_cases hlc : MvPolynomial.aeval a q.leadingCoeff = 0
            · obtain ⟨⟨e, he, he_ev⟩, _⟩ := hC_z K a ha
              refine ⟨(.and φ_z e.1, e.2), ?_, ⟨hφ_z_iff.mpr hlc, he_ev⟩⟩
              exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
            · have ha' : ∀ r ∈ L_done ++ [q], 0 < r.natDegree → MvPolynomial.aeval a r.leadingCoeff ≠ 0 := by
                intro r hr hrpos
                rcases List.mem_append.mp hr with h1 | h2
                · exact ha r h1 hrpos
                · rw [List.mem_singleton.mp h2]; exact hlc
              obtain ⟨⟨e, he, he_ev⟩, _⟩ := hC_nz K a ha'
              refine ⟨(.and φ_nz e.1, e.2), ?_, ⟨hφ_nz_iff.mpr hlc, he_ev⟩⟩
              exact List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩)
          · intro e he he_ev
            rcases List.mem_append.mp he with h1 | h2
            · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h1
              rcases he_ev with ⟨hnz, he'_ev⟩
              have hlc : MvPolynomial.aeval a q.leadingCoeff ≠ 0 := hφ_nz_iff.mp hnz
              have ha' : ∀ r ∈ L_done ++ [q], 0 < r.natDegree → MvPolynomial.aeval a r.leadingCoeff ≠ 0 := by
                intro r hr hrpos
                rcases List.mem_append.mp hr with h1 | h2
                · exact ha r h1 hrpos
                · rw [List.mem_singleton.mp h2]; exact hlc
              have hres := (hC_nz K a ha').2 e' he' he'_ev
              simpa [List.append_assoc] using hres
            · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h2
              rcases he_ev with ⟨hz, he'_ev⟩
              have hlc : MvPolynomial.aeval a q.leadingCoeff = 0 := hφ_z_iff.mp hz
              have hres := (hC_z K a ha).2 e' he' he'_ev
              have hmap_eq : (L_done ++ q.eraseLead :: rest).map (Polynomial.map (MvPolynomial.aeval a).toRingHom) =
                  (L_done ++ q :: rest).map (Polynomial.map (MvPolynomial.aeval a).toRingHom) := by
                simp only [List.map_append, List.map_cons]
                congr 2
                exact map_eraseLead_eq_of_leadingCoeff_zero (MvPolynomial.aeval a).toRingHom hlc
              rw [hmap_eq] at hres
              exact hres
  obtain ⟨C, hC⟩ := haux (sumDeg L + L.length) [] L le_rfl (Or.inr ⟨rfl, le_rfl⟩)
  refine ⟨C, fun K _ _ _ a _ => hC K a (fun _ h => False.elim (List.not_mem_nil h))⟩

private lemma exists_maxDeg_idx {L : List (ParamPoly n)} (hpos : 0 < maxDeg L) :
    ∃ (idx : ℕ) (hidx : idx < L.length), L[idx].natDegree = maxDeg L := by
  induction L with
  | nil => simp [maxDeg] at hpos
  | cons p rest ih =>
    have hmax_cons : maxDeg (p :: rest) = max p.natDegree (maxDeg rest) := rfl
    rw [hmax_cons] at hpos ⊢
    by_cases hle : maxDeg rest ≤ p.natDegree
    · rw [max_eq_left hle]
      exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · push Not at hle
      rw [max_eq_right hle.le]
      obtain ⟨idx, hidx, heq⟩ := ih (lt_of_le_of_lt (Nat.zero_le _) hle)
      exact ⟨idx + 1, Nat.succ_lt_succ hidx, heq⟩

private lemma natDegree_map_eq_of_leadingCoeff_ne_zero {K : Type*} [Field K]
    (φ : MvPolynomial (Fin n) ℝ →+* K) {p : ParamPoly n}
    (hlc : φ p.leadingCoeff ≠ 0) :
    (p.map φ).natDegree = p.natDegree ∧ (p.map φ).leadingCoeff = φ p.leadingCoeff := by
  have hle : (p.map φ).natDegree ≤ p.natDegree := natDegree_map_le
  have hge : p.natDegree ≤ (p.map φ).natDegree :=
    le_natDegree_of_ne_zero (by rw [Polynomial.coeff_map]; exact hlc)
  have hd : (p.map φ).natDegree = p.natDegree := le_antisymm hle hge
  refine ⟨hd, ?_⟩
  rw [Polynomial.leadingCoeff, hd, Polynomial.coeff_map, Polynomial.leadingCoeff]

private lemma derivative_natDegree_and_leadingCoeff {p : ParamPoly n} (hp : 1 < p.natDegree) :
    (derivative p).natDegree = p.natDegree - 1 ∧
      (derivative p).leadingCoeff = (p.natDegree : MvPolynomial (Fin n) ℝ) * p.leadingCoeff := by
  have hle : (derivative p).natDegree ≤ p.natDegree - 1 := natDegree_derivative_le p
  have hcoeff : (derivative p).coeff (p.natDegree - 1) =
      (p.natDegree : MvPolynomial (Fin n) ℝ) * p.leadingCoeff := by
    rw [coeff_derivative, leadingCoeff, mul_comm]
    have hsub : p.natDegree - 1 + 1 = p.natDegree := Nat.sub_add_cancel (by omega)
    rw [hsub]
    norm_cast
    rw [hsub]
  have hp0 : p ≠ 0 := fun h => by simp [h] at hp
  have hne : (derivative p).coeff (p.natDegree - 1) ≠ 0 := by
    rw [hcoeff]
    apply mul_ne_zero
    · exact Nat.cast_ne_zero.mpr (by omega)
    · exact leadingCoeff_ne_zero.mpr hp0
  have hge : p.natDegree - 1 ≤ (derivative p).natDegree := le_natDegree_of_ne_zero hne
  have hdeg : (derivative p).natDegree = p.natDegree - 1 := le_antisymm hle hge
  exact ⟨hdeg, by rw [leadingCoeff, hdeg, hcoeff]⟩

/-- Compute `activeL` for `dropColTable 0` directly from `M` and the first row of `T_swap`
(which realizes `dp :: M`). -/
private def activeColsFromTable (M : List (ParamPoly n)) (T_swap : List (List Sign)) : List Bool :=
  M.zipIdx.map fun ⟨q, i⟩ =>
    decide (0 < q.natDegree) ||
      match T_swap with
      | row :: _ => row[i + 1]? != some .zero
      | [] => false

/-- **Main Recursion Theorem (Cohen–Hörmander Sign-Table Cover):**
For every finite list `L` of parametric polynomials over `ℝ[X₁, ..., Xₙ][X]`, there exists a finite
quantifier-free cover `C` of `(SignFormula n, SignTable)` pairs that is exact over EVERY real
closed field `K ⊇ ℝ`. -/
theorem exists_signTable_cover (L : List (ParamPoly n)) :
    ∃ C : List (SignFormula n × List (List Sign)),
      IsTableCover (fun _ _ _ _ _ => True) L C := by
  have hmain : ∀ d : ℕ, ∀ c : ℕ, ∀ M : List (ParamPoly n),
      maxDeg M = d → countMaxDeg M = c →
      ∃ C, IsTableCover (fun _ _ _ _ _ => True) M C := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih_d =>
      intro c
      induction c using Nat.strong_induction_on with
      | ind c ih_c =>
        intro M hMd hMc
        apply reduceLeading_cover M
        intro L' hord
        rw [hMd, hMc] at hord
        -- If `(maxDeg L', countMaxDeg L')` strictly dropped, invoke `ih_d` or `ih_c` directly!
        by_cases hlt_d : maxDeg L' < d
        · obtain ⟨C, hC⟩ := ih_d (maxDeg L') hlt_d (countMaxDeg L') L' rfl rfl
          exact ⟨C, fun K _ _ _ a _ => hC K a trivial⟩
        have heq_d : maxDeg L' = d := by
          rcases hord with h | ⟨heq, _⟩
          · exact False.elim (hlt_d h)
          · exact heq
        by_cases hlt_c : countMaxDeg L' < c
        · obtain ⟨C, hC⟩ := ih_c (countMaxDeg L') hlt_c L' heq_d rfl
          exact ⟨C, fun K _ _ _ a _ => hC K a trivial⟩
        -- Now `maxDeg L' = d` and `countMaxDeg L' = c` (with nonzero leading coeffs on `0 < deg`).
        -- Base case: `d = 0`.
        by_cases hd0 : d = 0
        · refine ⟨(constCoverAux L').map (fun (φ, row) => (φ, [row])), ?_⟩
          have hdeg0 : ∀ p ∈ L', p.natDegree = 0 := fun p hp => by
            have := natDegree_le_maxDeg hp; omega
          have hcov := constCover_isTableCover L' hdeg0
          exact fun K _ _ _ a _ => hcov K a trivial
        -- Inductive step: `0 < d`.
        have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        obtain ⟨idx, hidx, hidx_deg⟩ := exists_maxDeg_idx (heq_d.symm ▸ hd_pos)
        rw [heq_d] at hidx_deg
        let p : ParamPoly n := L'[idx]
        have hp_deg : p.natDegree = d := hidx_deg
        let L_rest : List (ParamPoly n) := L'.take idx ++ L'.drop (idx + 1)
        have hmove_eq : moveToFront idx L' = p :: L_rest := by
          simp only [moveToFront, List.getElem?_eq_getElem hidx, p, L_rest]
        let dp : ParamPoly n := derivative p
        let L_core : List (ParamPoly n) := dp :: L_rest
        let Rems : List (ParamPoly n) := L_core.map (fun g => if 0 < g.natDegree then evenPseudoRem p g else 0)
        let L_sub : List (ParamPoly n) := L_core ++ Rems
        -- Show `(maxDeg L_sub, countMaxDeg L_sub) < (d, c)`!
        have hLrest_le : ∀ q ∈ L_rest, q.natDegree ≤ d := fun q hq => by
          rw [← heq_d]
          rcases List.mem_append.mp hq with h1 | h2
          · exact natDegree_le_maxDeg (List.mem_of_mem_take h1)
          · exact natDegree_le_maxDeg (List.mem_of_mem_drop h2)
        have hdp_lt : dp.natDegree < d := by
          have := natDegree_derivative_le p
          change (derivative p).natDegree < d
          omega
        have hRems_lt : ∀ r ∈ Rems, r.natDegree < d := by
          intro r hr
          obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
          have hg_le : g.natDegree ≤ d := by
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hdp_lt.le
            · exact hLrest_le g hg'
          split_ifs with hgpos
          · rcases (evenPseudoRem_spec p g hgpos).2 with h0 | hlt
            · rw [h0, natDegree_zero]; exact hd_pos
            · exact lt_of_lt_of_le hlt hg_le
          · rw [natDegree_zero]; exact hd_pos
        have hLsub_le : maxDeg L_sub ≤ d := by
          rw [maxDeg_le_iff]
          intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · rcases List.mem_cons.mp h1 with rfl | h1'
            · exact hdp_lt.le
            · exact hLrest_le q h1'
          · exact (hRems_lt q h2).le
        have hC_sub_ex : ∃ C_sub, IsTableCover (fun _ _ _ _ _ => True) L_sub C_sub := by
          rcases lt_or_eq_of_le hLsub_le with hsub_lt | hsub_eq
          · exact ih_d (maxDeg L_sub) hsub_lt (countMaxDeg L_sub) L_sub rfl rfl
          · have hsub_cnt : countMaxDeg L_sub < c := by
              have hc_eq : countMaxDeg L' = c := by
                rcases hord with h | ⟨_, hle⟩
                · exact False.elim (hlt_d h)
                · omega
              -- Compare `(L_sub.filter (deg = d)).length` with `(L'.filter (deg = d)).length`
              have hL'_split : L' = L'.take idx ++ p :: L'.drop (idx + 1) := by
                have := List.cons_getElem_drop_succ (h := hidx)
                rw [this, List.take_append_drop]
              have hL'_cnt : countMaxDeg L' =
                  (L_rest.filter (fun q => decide (q.natDegree = d))).length + 1 := by
                rw [countMaxDeg, heq_d]
                conv_lhs => rw [hL'_split]
                simp only [L_rest, List.filter_append, List.filter_cons, hp_deg, decide_true,
                  ite_true, List.length_append, List.length_cons]
                omega
              have hRems_filt : Rems.filter (fun q => decide (q.natDegree = d)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro r hr; simp; exact (hRems_lt r hr).ne
              have hdp_filt : decide (dp.natDegree = d) = false := by simp; exact hdp_lt.ne
              have hsub_cnt_eq : countMaxDeg L_sub =
                  (L_rest.filter (fun q => decide (q.natDegree = d))).length := by
                simp only [countMaxDeg, hsub_eq, L_sub, L_core, List.filter_append, List.filter_cons,
                  hdp_filt, Bool.false_eq_true, ite_false, hRems_filt, List.append_nil]
              omega
            exact ih_c (countMaxDeg L_sub) hsub_cnt L_sub hsub_eq rfl
        obtain ⟨C_sub, hC_sub⟩ := hC_sub_ex
        -- Build the cover for `L'` from `C_sub` by branching on `s_pos ∈ [.neg, .pos]`!
        let degPos : List Bool := L_core.map (fun g => decide (0 < g.natDegree))
        let buildTable (s_pos : Sign) (T_sub : List (List Sign)) : List (List Sign) :=
          let (T_core, pAtRoots) := extractCoreAndP L_core.length degPos T_sub
          let s_neg := if Even p.natDegree then s_pos else s_pos.flip
          let T_ext := extendTableAux s_neg T_core pAtRoots s_pos
          let T_swap := T_ext.map (moveToFront 1)
          let activeL := activeColsFromTable (p :: L_rest) T_swap
          let T_drop := dropColTable 0 activeL T_swap
          T_drop.map (moveFromFront idx)
        let C' : List (SignFormula n × List (List Sign)) :=
          [Sign.neg, Sign.pos].flatMap fun s_pos =>
            C_sub.map fun (φ, T_sub) => (.and (.atom p.leadingCoeff s_pos) φ, buildTable s_pos T_sub)
        refine ⟨C', ?_⟩
        intro K _ _ _ a hlead
        letI : LinearOrder K := realClosedLinearOrder K
        haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
        let ev : MvPolynomial (Fin n) ℝ →+* K := (MvPolynomial.aeval a).toRingHom
        have hp_mem : p ∈ L' := List.getElem_mem hidx
        have hp_deg_pos : 0 < p.natDegree := by omega
        have hp_lc : ev p.leadingCoeff ≠ 0 := hlead p hp_mem hp_deg_pos
        have hp_map := natDegree_map_eq_of_leadingCoeff_ne_zero ev hp_lc
        obtain ⟨⟨e₀, he₀, he₀_ev⟩, hC_sub_sound⟩ := hC_sub K a trivial
        constructor
        · let s₀ : Sign := signOf (ev p.leadingCoeff)
          have hs₀_mem : s₀ ∈ [Sign.neg, Sign.pos] := by
            have hne0 : s₀ ≠ .zero := fun h => hp_lc (signOf_eq_zero.mp h)
            cases hs : s₀ <;> simp [hs] at hne0 ⊢
          refine ⟨(.and (.atom p.leadingCoeff s₀) e₀.1, buildTable s₀ e₀.2), ?_, ⟨rfl, he₀_ev⟩⟩
          rw [List.mem_flatMap]
          exact ⟨s₀, hs₀_mem, List.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
        · intro e he he_ev
          rw [List.mem_flatMap] at he
          obtain ⟨s_pos, _, he_map⟩ := he
          obtain ⟨e_sub, he_sub, rfl⟩ := List.mem_map.mp he_map
          rcases he_ev with ⟨hs_pos_eq, he_sub_ev⟩
          have hT_sub : RealizesTable (L_sub.map (Polynomial.map ev)) e_sub.2 :=
            hC_sub_sound e_sub he_sub he_sub_ev
          rw [List.map_append] at hT_sub
          -- Step 1: apply `realizesTable_extractCoreAndP`
          have hlen_rems : (Rems.map (Polynomial.map ev)).length = (L_core.map (Polynomial.map ev)).length := by
            simp [Rems]
          have hdlen : degPos.length = (L_core.map (Polynomial.map ev)).length := by
            simp [degPos]
          have hdegPos_spec : ∀ (i : ℕ) (hi : i < (L_core.map (Polynomial.map ev)).length),
              degPos[i]'(hdlen ▸ hi) = true ↔ 0 < ((L_core.map (Polynomial.map ev))[i]).natDegree := by
            intro i hi
            have hi' : i < L_core.length := by simpa using hi
            simp only [degPos, List.getElem_map, decide_eq_true_eq]
            cases i with
            | zero =>
              change 0 < dp.natDegree ↔ 0 < (dp.map ev).natDegree
              by_cases hd1 : d = 1
              · have hdp0 : dp.natDegree = 0 := by
                  have := natDegree_derivative_le p; change (derivative p).natDegree = 0; omega
                have hdpK0 : (dp.map ev).natDegree = 0 := by
                  have : (dp.map ev).natDegree ≤ dp.natDegree := natDegree_map_le
                  omega
                omega
              · have hp_gt1 : 1 < p.natDegree := by omega
                obtain ⟨hdp_deg, hdp_lc⟩ := derivative_natDegree_and_leadingCoeff hp_gt1
                have hdp_lc_ne : ev dp.leadingCoeff ≠ 0 := by
                  rw [hdp_lc, map_mul, map_natCast]
                  exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp_lc
                rw [(natDegree_map_eq_of_leadingCoeff_ne_zero ev hdp_lc_ne).1]
            | succ j =>
              have hj : j < L_rest.length := by simpa [L_core] using hi'
              change 0 < L_rest[j].natDegree ↔ 0 < (L_rest[j].map ev).natDegree
              have hmem_L' : L_rest[j] ∈ L' := by
                have hmem := List.getElem_mem hj
                rcases List.mem_append.mp hmem with h1 | h2
                · exact List.mem_of_mem_take h1
                · exact List.mem_of_mem_drop h2
              constructor
              · intro hpos
                rw [(natDegree_map_eq_of_leadingCoeff_ne_zero ev (hlead _ hmem_L' hpos)).1]
                exact hpos
              · intro hpos
                exact lt_of_lt_of_le hpos natDegree_map_le
          have hrem_sign : ∀ (i : ℕ) (hi : i < (L_core.map (Polynomial.map ev)).length) (r : K),
              0 < ((L_core.map (Polynomial.map ev))[i]).natDegree →
              ((L_core.map (Polynomial.map ev))[i]).eval r = 0 →
              signOf ((p.map ev).eval r) = signOf (((Rems.map (Polynomial.map ev))[i]'(hlen_rems ▸ hi)).eval r) := by
            intro i hi r hpos hroot
            have hi' : i < L_core.length := by simpa using hi
            have hg_pos : 0 < L_core[i].natDegree := by
              have := (hdegPos_spec i hi).mpr hpos
              simpa [degPos] using this
            have hg_lc : ev L_core[i].leadingCoeff ≠ 0 := by
              cases i with
              | zero =>
                change ev dp.leadingCoeff ≠ 0
                have hp_gt1 : 1 < p.natDegree := by
                  have := natDegree_derivative_le p
                  change 0 < (derivative p).natDegree at hg_pos
                  omega
                obtain ⟨_, hdp_lc⟩ := derivative_natDegree_and_leadingCoeff hp_gt1
                rw [hdp_lc, map_mul, map_natCast]
                exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hp_lc
              | succ j =>
                have hj : j < L_rest.length := by simpa [L_core] using hi'
                have hmem_L' : L_rest[j] ∈ L' := by
                  rcases List.mem_append.mp (List.getElem_mem hj) with h1 | h2
                  · exact List.mem_of_mem_take h1
                  · exact List.mem_of_mem_drop h2
                exact hlead _ hmem_L' hg_pos
            simp only [Rems, List.getElem_map, hg_pos, ite_true]
            simp only [List.getElem_map] at hroot
            exact signOf_eval_evenPseudoRem ev p L_core[i] hg_pos hg_lc hroot
          obtain ⟨rs_core, hrs_core, hextract⟩ :=
            realizesTable_extractCoreAndP (p := p.map ev) hT_sub hlen_rems degPos hdlen hdegPos_spec hrem_sign
          have hcore_len : (L_core.map (Polynomial.map ev)).length = L_core.length := List.length_map _
          rw [hcore_len] at hextract
          -- Step 2: apply `realizesTable_extendTableAux`
          have hdp_map : dp.map ev = derivative (p.map ev) := (Polynomial.derivative_map p ev).symm
          have hLcore_map : L_core.map (Polynomial.map ev) =
              derivative (p.map ev) :: L_rest.map (Polynomial.map ev) := by
            simp only [L_core, List.map_cons, hdp_map]
          rw [hLcore_map] at hrs_core hextract
          have hext := realizesTable_extendTableAux (p.map ev) (hp_map.1.symm ▸ hp_deg_pos)
            (L_rest.map (Polynomial.map ev)) hrs_core
          have hs_pos_eq' : signOf (p.map ev).leadingCoeff = s_pos := by
            rw [hp_map.2]; exact hs_pos_eq
          have hdeg_even : Even (p.map ev).natDegree ↔ Even p.natDegree := by rw [hp_map.1]
          -- Step 3: swap columns 0 and 1, then drop column 0 (`derivative (p.map ev)`), then `moveFromFront idx`
          have hswap : RealizesTable
              (derivative (p.map ev) :: p.map ev :: L_rest.map (Polynomial.map ev))
              ((extendTableAux
                (if Even p.natDegree then s_pos else s_pos.flip)
                (signTable (derivative (p.map ev) :: L_rest.map (Polynomial.map ev)) rs_core)
                (rs_core.map (fun r => signOf ((p.map ev).eval r))) s_pos).map (moveToFront 1)) := by
            have h1 := realizesTable_moveToFront hext (idx := 1) (by simp)
            rw [moveToFront_swap01] at h1
            simpa [hs_pos_eq', hdeg_even] using h1
          set T_swap := (extendTableAux
            (if Even p.natDegree then s_pos else s_pos.flip)
            (signTable (derivative (p.map ev) :: L_rest.map (Polynomial.map ev)) rs_core)
            (rs_core.map (fun r => signOf ((p.map ev).eval r))) s_pos).map (moveToFront 1)
          -- Verify `activeColsFromTable (p :: L_rest) T_swap` marks exactly nonzero entries of `(p :: L_rest).map (Polynomial.map ev)`
          have hact_len : (activeColsFromTable (p :: L_rest) T_swap).length =
              (p.map ev :: L_rest.map (Polynomial.map ev)).length := by
            simp [activeColsFromTable]
          have hact_spec : ∀ (i : ℕ) (hi : i < (p.map ev :: L_rest.map (Polynomial.map ev)).length),
              (activeColsFromTable (p :: L_rest) T_swap)[i]'(hact_len ▸ hi) = true ↔
                (p.map ev :: L_rest.map (Polynomial.map ev))[i] ≠ 0 := by
            intro i hi
            have hi' : i < (p :: L_rest).length := by simpa using hi
            have hmem_L' : (p :: L_rest)[i] ∈ L' := by
              cases i with
              | zero => exact hp_mem
              | succ j =>
                have hj : j < L_rest.length := Nat.lt_of_succ_lt_succ hi'
                rcases List.mem_append.mp (List.getElem_mem hj) with h1 | h2
                · exact List.mem_of_mem_take h1
                · exact List.mem_of_mem_drop h2
            simp only [activeColsFromTable, List.getElem_map, List.getElem_zipIdx, zero_add,
              Bool.or_eq_true, decide_eq_true_eq]
            have hget_eq : (p.map ev :: L_rest.map (Polynomial.map ev))[i] = ((p :: L_rest)[i]).map ev := by
              cases i <;> simp
            rw [hget_eq]
            by_cases hpos : 0 < ((p :: L_rest)[i]).natDegree
            · simp only [hpos, true_or, true_iff]
              intro h0
              have hlc := hlead _ hmem_L' hpos
              have := (natDegree_map_eq_of_leadingCoeff_ne_zero ev hlc).2
              rw [h0, leadingCoeff_zero] at this
              exact hlc this.symm
            · simp only [hpos, false_or]
              have hdeg0 : ((p :: L_rest)[i]).natDegree = 0 := Nat.eq_zero_of_not_pos hpos
              have hqC : (p :: L_rest)[i] = C (((p :: L_rest)[i]).coeff 0) :=
                eq_C_of_natDegree_eq_zero hdeg0
              obtain ⟨rs_sw, _, hTsw⟩ := hswap
              have hsp_ne : samplePoints rs_sw ≠ [] := by
                cases rs_sw <;> simp [samplePoints]
              cases hsp_eq : samplePoints rs_sw with
              | nil => exact False.elim (hsp_ne hsp_eq)
              | cons t₀ ts =>
                have hTsw_cons : T_swap =
                    ((derivative (p.map ev) :: p.map ev :: L_rest.map (Polynomial.map ev)).map
                      (fun q => signOf (q.eval t₀))) ::
                    ts.map (fun t => (derivative (p.map ev) :: p.map ev :: L_rest.map (Polynomial.map ev)).map
                      (fun q => signOf (q.eval t))) := by
                  rw [hTsw, signTable, hsp_eq, List.map_cons]
                rw [hTsw_cons]
                have hrow_idx :
                    ((derivative (p.map ev) :: p.map ev :: L_rest.map (Polynomial.map ev)).map
                      (fun q => signOf (q.eval t₀)))[i + 1]? =
                    some (signOf ((((p :: L_rest)[i]).map ev).eval t₀)) := by
                  have hi_lt : i + 1 < ((derivative (p.map ev) :: p.map ev :: L_rest.map (Polynomial.map ev)).map
                      (fun q => signOf (q.eval t₀))).length := by
                    simp only [List.length_map, List.length_cons] at hi ⊢; omega
                  rw [List.getElem?_eq_getElem hi_lt]
                  simp only [List.getElem_map, List.getElem_cons_succ, hget_eq]
                dsimp only
                rw [hrow_idx]
                simp only [bne_iff_ne, ne_eq, Option.some.injEq]
                rw [hqC, Polynomial.map_C, eval_C, signOf_eq_zero, C_eq_zero]
          have hdrop := realizesTable_dropCol hswap (activeColsFromTable (p :: L_rest) T_swap) hact_len hact_spec
          have hfinal := realizesTable_moveFromFront hdrop (idx := idx) (by simp [L_rest]; omega)
          have hlist_eq : moveFromFront idx (p.map ev :: L_rest.map (Polynomial.map ev)) =
              L'.map (Polynomial.map ev) := by
            have h1 : (p.map ev :: L_rest.map (Polynomial.map ev)) =
                (moveToFront idx L').map (Polynomial.map ev) := by
              rw [hmove_eq, List.map_cons]
            rw [h1]
            have hcomm : ∀ (l : List (ParamPoly n)),
                moveFromFront idx (l.map (Polynomial.map ev)) = (moveFromFront idx l).map (Polynomial.map ev) := by
              intro l
              cases l with
              | nil => simp [moveFromFront]
              | cons a rest => simp [moveFromFront]
            rw [hcomm, moveFromFront_moveToFront hidx]
          rw [hlist_eq] at hfinal
          -- Match `buildTable s_pos e_sub.2` with `T_drop.map (moveFromFront idx)`
          show RealizesTable (L'.map (Polynomial.map ev)) (buildTable s_pos e_sub.2)
          dsimp only [buildTable]
          rw [hextract]
          exact hfinal
  exact hmain (maxDeg L) (countMaxDeg L) L rfl rfl

end Cover

/-! ## Multi-Variable Quantifier Elimination and Real Transfer -/

section QE

private lemma aeval_finSuccEquiv {n : ℕ} {K : Type*} [CommRing K] [Algebra ℝ K]
    (a : Fin n → K) (x : K) (f : MvPolynomial (Fin (n + 1)) ℝ) :
    MvPolynomial.aeval (Fin.cons x a) f =
      ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.aeval a).toRingHom).eval x := by
  let lhs : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] K := MvPolynomial.aeval (Fin.cons x a)
  let rhs : MvPolynomial (Fin (n + 1)) ℝ →ₐ[ℝ] K :=
    ((Polynomial.aeval x).restrictScalars ℝ).comp
      ((Polynomial.mapAlgHom (MvPolynomial.aeval a)).comp
        (MvPolynomial.finSuccEquiv ℝ n).toAlgHom)
  have h : lhs = rhs := by
    apply MvPolynomial.algHom_ext
    intro j
    refine Fin.cases ?_ ?_ j
    · simp [lhs, rhs, MvPolynomial.finSuccEquiv_X_zero]
    · intro i
      simp [lhs, rhs, MvPolynomial.finSuccEquiv_X_succ]
  have hfun := AlgHom.congr_fun h f
  change MvPolynomial.aeval (Fin.cons x a) f =
    Polynomial.aeval x ((MvPolynomial.finSuccEquiv ℝ n f).map (MvPolynomial.aeval a).toRingHom) at hfun
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Algebra.algebraMap_self, Polynomial.map_id] at hfun
  exact hfun

private def collectPolys {m : ℕ} : SignFormula m → List (MvPolynomial (Fin m) ℝ)
  | .tt => []
  | .ff => []
  | .atom f _ => [f]
  | .and ψ₁ ψ₂ => collectPolys ψ₁ ++ collectPolys ψ₂
  | .or ψ₁ ψ₂ => collectPolys ψ₁ ++ collectPolys ψ₂

private def evalOnRow {m : ℕ} (polys : List (MvPolynomial (Fin m) ℝ)) (row : List Sign) :
    SignFormula m → Bool
  | .tt => true
  | .ff => false
  | .atom f s =>
      open Classical in
      match (List.zip polys row).find? (fun p => decide (p.1 = f)) with
      | some (_, s') => s' == s
      | none => false
  | .and ψ₁ ψ₂ => evalOnRow polys row ψ₁ && evalOnRow polys row ψ₂
  | .or ψ₁ ψ₂ => evalOnRow polys row ψ₁ || evalOnRow polys row ψ₂

private lemma evalOnRow_spec {m : ℕ} {K : Type*} [Field K] [IsRealClosed K] [Algebra ℝ K]
    (polys : List (MvPolynomial (Fin m) ℝ)) (y : Fin m → K) (ψ : SignFormula m)
    (hsub : ∀ f ∈ collectPolys ψ, f ∈ polys) :
    letI : LinearOrder K := realClosedLinearOrder K
    evalOnRow polys (polys.map (fun f => signOf (MvPolynomial.aeval y f))) ψ = true ↔ ψ.eval y := by
  letI : LinearOrder K := realClosedLinearOrder K
  induction ψ with
  | tt => simp [evalOnRow, SignFormula.eval]
  | ff => simp [evalOnRow, SignFormula.eval]
  | atom f s =>
    simp only [evalOnRow, SignFormula.eval]
    have hf : f ∈ polys := hsub f (by simp [collectPolys])
    open Classical in
    have hfind : ∃ p ∈ List.zip polys (polys.map (fun g => signOf (MvPolynomial.aeval y g))),
        decide (p.1 = f) = true := by
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hf
      refine ⟨(polys[i], signOf (MvPolynomial.aeval y polys[i])), ?_, by simp⟩
      rw [List.mem_iff_getElem]
      exact ⟨i, by simp [hi], by simp⟩
    cases hres : (List.zip polys (polys.map (fun g => signOf (MvPolynomial.aeval y g)))).find?
        (fun p => decide (p.1 = f)) with
    | none =>
      rw [List.find?_eq_none] at hres
      obtain ⟨p, hp, hpf⟩ := hfind
      exact False.elim (hres p hp hpf)
    | some p =>
      have hp_mem := List.mem_of_find?_eq_some hres
      have hp_eq : p.1 = f := by
        have hsome := List.find?_some hres
        exact of_decide_eq_true hsome
      obtain ⟨i, hi, hpi⟩ := List.mem_iff_getElem.mp hp_mem
      simp only [List.length_zip, List.length_map, min_self] at hi
      simp only [List.getElem_zip, List.getElem_map] at hpi
      have hp2 : p.2 = signOf (MvPolynomial.aeval y f) := by
        have h1 : p.1 = polys[i] := (congrArg Prod.fst hpi).symm
        have h2 : p.2 = signOf (MvPolynomial.aeval y polys[i]) := (congrArg Prod.snd hpi).symm
        rw [h2, ← h1, hp_eq]
      simp [hp2]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [evalOnRow, Bool.and_eq_true, SignFormula.eval]
    exact and_congr
      (ih₁ (fun f hf => hsub f (List.mem_append_left _ hf)))
      (ih₂ (fun f hf => hsub f (List.mem_append_right _ hf)))
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [evalOnRow, Bool.or_eq_true, SignFormula.eval]
    exact or_congr
      (ih₁ (fun f hf => hsub f (List.mem_append_left _ hf)))
      (ih₂ (fun f hf => hsub f (List.mem_append_right _ hf)))

/-- **One-Variable Quantifier Elimination:** For every `φ : SignFormula (n + 1)`, there is a
quantifier-free `ψ : SignFormula n` equivalent to `∃ x, φ(x, a)` uniformly over EVERY real closed
field `K ⊇ ℝ`. -/
theorem exists_one_var_qe {n : ℕ} (φ : SignFormula (n + 1)) :
    ∃ ψ : SignFormula n,
      ∀ (K : Type) [Field K] [IsRealClosed K] [Algebra ℝ K] (a : Fin n → K),
        ψ.eval a ↔ ∃ x : K, φ.eval (Fin.cons x a) := by
  let polys := collectPolys φ
  let L : List (ParamPoly n) := polys.map (fun f => MvPolynomial.finSuccEquiv ℝ n f)
  obtain ⟨C, hC⟩ := exists_signTable_cover L
  let ψ : SignFormula n :=
    SignFormula.bigOr ((C.filter (fun e => e.2.any (fun row => evalOnRow polys row φ))).map Prod.fst)
  refine ⟨ψ, ?_⟩
  intro K _ _ _ a
  letI : LinearOrder K := realClosedLinearOrder K
  obtain ⟨⟨e₀, he₀, he₀_ev⟩, hC_sound⟩ := hC K a trivial
  have htable_iff : ∀ T : List (List Sign),
      RealizesTable (L.map (Polynomial.map (MvPolynomial.aeval a).toRingHom)) T →
      (T.any (fun row => evalOnRow polys row φ) = true ↔ ∃ x : K, φ.eval (Fin.cons x a)) := by
    intro T hT
    obtain ⟨rs, hrs, rfl⟩ := hT
    rw [List.any_eq_true]
    constructor
    · rintro ⟨row, hrow_mem, hrow_ev⟩
      obtain ⟨x, hrow_eq⟩ := (exists_signs_iff_mem_signTable hrs row).mpr hrow_mem
      have hrow_eq' : row = polys.map (fun f => signOf (MvPolynomial.aeval (Fin.cons x a) f)) := by
        rw [← hrow_eq]
        simp only [L, List.map_map, Function.comp_def]
        refine List.map_congr_left fun f _ => ?_
        rw [aeval_finSuccEquiv]
      rw [hrow_eq'] at hrow_ev
      exact ⟨x, (evalOnRow_spec polys (Fin.cons x a) φ (fun _ h => h)).mp hrow_ev⟩
    · rintro ⟨x, hx⟩
      let row := polys.map (fun f => signOf (MvPolynomial.aeval (Fin.cons x a) f))
      have hrow_eq : (L.map (Polynomial.map (MvPolynomial.aeval a).toRingHom)).map
          (fun p => signOf (p.eval x)) = row := by
        simp only [L, row, List.map_map, Function.comp_def]
        refine List.map_congr_left fun f _ => ?_
        rw [aeval_finSuccEquiv]
      have hrow_mem : row ∈ signTable (L.map (Polynomial.map (MvPolynomial.aeval a).toRingHom)) rs :=
        (exists_signs_iff_mem_signTable hrs row).mp ⟨x, hrow_eq⟩
      exact ⟨row, hrow_mem, (evalOnRow_spec polys (Fin.cons x a) φ (fun _ h => h)).mpr hx⟩
  rw [SignFormula.eval_bigOr]
  constructor
  · rintro ⟨χ, hχ_mem, hχ_ev⟩
    obtain ⟨e, he_filt, rfl⟩ := List.mem_map.mp hχ_mem
    obtain ⟨he_C, he_any⟩ := List.mem_filter.mp he_filt
    exact (htable_iff e.2 (hC_sound e he_C hχ_ev)).mp he_any
  · intro hex
    have he₀_any : e₀.2.any (fun row => evalOnRow polys row φ) = true :=
      (htable_iff e₀.2 (hC_sound e₀ he₀ he₀_ev)).mpr hex
    refine ⟨e₀.1, List.mem_map.mpr ⟨e₀, List.mem_filter.mpr ⟨he₀, he₀_any⟩, rfl⟩, he₀_ev⟩

/-- **Existential Transfer Theorem (Tarski–Seidenberg):** An existential sign formula over `ℝ` has a
solution in a real closed extension `K ⊇ ℝ` if and only if it has a solution in `ℝ`. -/
theorem exists_elim_fin : ∀ (n : ℕ) (φ : SignFormula n)
    (K : Type) [Field K] [IsRealClosed K] [Algebra ℝ K],
    (∃ y : Fin n → K, φ.eval y) ↔ (∃ x : Fin n → ℝ, φ.eval x) := by
  intro n
  induction n with
  | zero =>
    intro φ K _ _ _
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.elim0, ?_⟩
      have hy0 : y = Fin.elim0 := funext fun i => i.elim0
      rw [hy0] at hy
      exact (SignFormula.eval_zero_iff (K := K) φ).mp hy
    · rintro ⟨x, hx⟩
      refine ⟨Fin.elim0, ?_⟩
      have hx0 : x = Fin.elim0 := funext fun i => i.elim0
      rw [hx0] at hx
      exact (SignFormula.eval_zero_iff (K := K) φ).mpr hx
  | succ n ih =>
    intro φ K _ _ _
    obtain ⟨ψ, hψ⟩ := exists_one_var_qe φ
    constructor
    · rintro ⟨y, hy⟩
      have hK : ∃ a : Fin n → K, ψ.eval a := by
        refine ⟨fun i => y i.succ, (hψ K _).mpr ⟨y 0, ?_⟩⟩
        have hy_eq : Fin.cons (y 0) (fun i => y i.succ) = y := Fin.cons_self_tail y
        rwa [hy_eq]
      obtain ⟨a, ha⟩ := (ih ψ K).mp hK
      obtain ⟨x₀, hx₀⟩ := (hψ ℝ a).mp ha
      exact ⟨Fin.cons x₀ a, hx₀⟩
    · rintro ⟨x, hx⟩
      have hR : ∃ a : Fin n → ℝ, ψ.eval a := by
        refine ⟨fun i => x i.succ, (hψ ℝ _).mpr ⟨x 0, ?_⟩⟩
        have hx_eq : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail x
        rwa [hx_eq]
      obtain ⟨a, ha⟩ := (ih ψ K).mpr hR
      obtain ⟨y₀, hy₀⟩ := (hψ K a).mp ha
      exact ⟨Fin.cons y₀ a, hy₀⟩

end QE

/-! ## Unconditional Headline Theorems -/

section Headline

open CRNT.RatioClosure.RealCertificate

private def bigAnd {n : ℕ} : List (SignFormula n) → SignFormula n
  | [] => .tt
  | φ :: rest => .and φ (bigAnd rest)

private lemma eval_bigAnd {n : ℕ} {K : Type*} [Field K] [IsRealClosed K] [Algebra ℝ K]
    (y : Fin n → K) (L : List (SignFormula n)) :
    (bigAnd L).eval y ↔ ∀ φ ∈ L, φ.eval y := by
  induction L with
  | nil => simp [bigAnd, SignFormula.eval]
  | cons φ rest ih => simp [bigAnd, SignFormula.eval, ih]

/-- **Unconditional Artin–Lang Homomorphism Transfer** for all finite `U, I`. -/
theorem transfer_unconditional (U I : Type) [Fintype U] [Fintype I] : Transfer U I := by
  intro G q B _ _ _ f hf hq
  obtain ⟨K, hK⟩ := exists_realClosed_extension B
  letI : IsRealClosed K := hK
  letI : Algebra ℝ K := RingHom.toAlgebra ((algebraMap B K).comp (algebraMap ℝ B))
  haveI : IsScalarTower ℝ B K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let g : MvPolynomial U ℝ →ₐ[ℝ] K := (IsScalarTower.toAlgHom ℝ B K).comp f
  have hgf : ∀ i, g (G i) = 0 := fun i => by simp [g, hf i]
  have hgq : g q ≠ 0 := by
    simp only [g, AlgHom.comp_apply, IsScalarTower.coe_toAlgHom']
    exact (map_ne_zero_iff _ (algebraMap B K).injective).mpr hq
  let n := Fintype.card U
  let eU : U ≃ Fin n := Fintype.equivFin U
  letI : LinearOrder K := realClosedLinearOrder K
  let y : Fin n → K := fun j => g (MvPolynomial.X (eU.symm j))
  have haeval_rename : ∀ (p : MvPolynomial U ℝ),
      MvPolynomial.aeval y (MvPolynomial.rename eU p) = g p := by
    intro p
    rw [MvPolynomial.aeval_rename]
    have hcomp : y ∘ eU = fun u => g (MvPolynomial.X u) := funext fun u => by simp [y]
    rw [hcomp]
    have : MvPolynomial.aeval (fun u => g (MvPolynomial.X u)) = g := by
      apply MvPolynomial.algHom_ext; intro u; simp
    exact AlgHom.congr_fun this p
  let eqList : List (SignFormula n) :=
    (Finset.univ : Finset I).toList.map (fun i => SignFormula.atom (MvPolynomial.rename eU (G i)) .zero)
  let φ : SignFormula n :=
    .and (bigAnd eqList) (.or (.atom (MvPolynomial.rename eU q) .pos) (.atom (MvPolynomial.rename eU q) .neg))
  have hy_sat : φ.eval y := by
    refine ⟨(eval_bigAnd y eqList).mpr ?_, ?_⟩
    · intro ψ hψ
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hψ
      simp only [SignFormula.eval, haeval_rename, hgf i, signOf_eq_zero]
    · simp only [SignFormula.eval, haeval_rename, signOf_eq_pos, signOf_eq_neg]
      rcases lt_or_gt_of_ne hgq with hlt | hgt
      · exact Or.inr hlt
      · exact Or.inl hgt
  obtain ⟨x', hx'⟩ := (exists_elim_fin n φ K).mp ⟨y, hy_sat⟩
  refine ⟨x' ∘ eU, ?_, ?_⟩
  · intro i
    have hmem : SignFormula.atom (MvPolynomial.rename eU (G i)) .zero ∈ eqList :=
      List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_univ i), rfl⟩
    have hi_ev := (eval_bigAnd x' eqList).mp hx'.1 _ hmem
    simp only [SignFormula.eval] at hi_ev
    have h0 : MvPolynomial.aeval x' (MvPolynomial.rename eU (G i)) = 0 := by
      letI : LinearOrder ℝ := realClosedLinearOrder ℝ
      exact signOf_eq_zero.mp hi_ev
    simpa [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] using h0
  · rcases hx'.2 with hpos | hneg
    · simp only [SignFormula.eval] at hpos
      have hne : MvPolynomial.aeval x' (MvPolynomial.rename eU q) ≠ 0 := by
        let _ : LinearOrder ℝ := realClosedLinearOrder ℝ
        intro h0; rw [h0, signOf_eq_zero.mpr rfl] at hpos; exact Sign.noConfusion hpos
      simpa [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] using hne
    · simp only [SignFormula.eval] at hneg
      have hne : MvPolynomial.aeval x' (MvPolynomial.rename eU q) ≠ 0 := by
        let _ : LinearOrder ℝ := realClosedLinearOrder ℝ
        intro h0; rw [h0, signOf_eq_zero.mpr rfl] at hneg; exact Sign.noConfusion hneg
      simpa [MvPolynomial.aeval_rename, MvPolynomial.aeval_eq_eval] using hne

/-- **Unrestricted Finite Real Nullstellensatz** (unconditional, zero `sorry`s, standard axioms). -/
theorem realNullstellensatz_unconditional (U I : Type) [Fintype U] [Fintype I] :
    RealNullstellensatz U I :=
  (nullstellensatz_iff_transfer (U := U) (I := I)).mpr (transfer_unconditional U I)

/-- **Hilbert's 17th Problem** (unconditional for every type `V`). -/
theorem hilbert17_unconditional (V : Type) : Hilbert17 V :=
  hilbert17_of_finite
    (fun U _ => hilbert17_of_nullstellensatz (realNullstellensatz_unconditional (Option U) Unit))
    V

/-- **Unconditional `BranchTransfer`** for every finite `U`. -/
theorem branchTransfer_unconditional (U : Type) [Fintype U] : BranchTransfer U :=
  all_iff_branch.mp (fun V J _ _ => realNullstellensatz_unconditional V J) U

/-- **Unconditional Finite Ratio-Closure Certificate Completeness** for every chemical reaction
network `N`, rate vector `κ`, and complex pair `(a, b)`: positive feasibility and monomial ratio
invariance hold if and only if no infeasibility certificate exists and a finite polynomial ratio
certificate exists. -/
theorem ratio_certificate_complete_unconditional {S : Type} [Fintype S] [DecidableEq S]
    (N : Network S) (κ : N.RateConstants) (a b : Complex S) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      ((¬ Certificate (liftSystem (N.steadyStatePolynomial κ)) 1) ∧ RatioCert N κ a b) :=
  certificate_iff N κ a b
    (realNullstellensatz_unconditional (S ⊕ S) (S ⊕ S))
    (realNullstellensatz_unconditional ((Bool × S) ⊕ (Bool × S)) ((Bool × S) ⊕ (Bool × S)))

end Headline

end
end CRNT.RatioClosure.RealClosed
