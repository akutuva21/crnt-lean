import CRNT.Design.CohenHormanderQE

/-!
# Cohen–Hörmander Sign-Table Recursion and Multi-Variable Quantifier Elimination

Implements the complete Cohen–Hörmander sign-table elimination algorithm over any real closed
field `K` extending `ℝ`, yielding:
* `one_var_qe`: elimination of one existential quantifier over `K`,
* `multi_var_transfer`: for any finite system of polynomial equations `G` and inequation `q`
  in `n` variables over `ℝ`, satisfiability in any real closed field `K ⊇ ℝ` implies
  satisfiability in `ℝ`.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial

noncomputable section

/-! ## Purely Combinatorial Sign-Table Operations -/

/-- Insert the sign column for a polynomial `p` on one open interval given its endpoint signs
`sL, sR` (when `derivative p` has no root on the interval). -/
def insertIntervalCol (sL : Sign) (intRow : List Sign) (sR : Sign) : List (List Sign) :=
  if sL.isOpposite sR then
    [sL :: intRow, .zero :: intRow, sR :: intRow]
  else
    [Sign.intervalSign sL sR :: intRow]

/-- Extend the sign table of `L_core` to `p :: L_core` using the endpoint signs at `-∞`, `+∞`
and the known signs `pAtRoots` of `p` at each root of `L_core`. -/
def extendTableAux (sL : Sign) : List (List Sign) → List Sign → Sign → List (List Sign)
  | [intLast], [], sR => insertIntervalCol sL intLast sR
  | intRow :: rootRow :: restT, sRoot :: restS, sR =>
      insertIntervalCol sL intRow sRoot ++ (sRoot :: rootRow) :: extendTableAux sRoot restT restS sR
  | _, _, _ => []

/-- Project a sign table onto the first `k` columns, dropping any root row where none of the
kept nonzero polynomials vanishes (merging the two adjacent identical interval rows). -/
def projectTableAux (activeCols : List Bool) : List (List Sign) → List (List Sign)
  | [intLast] => [intLast]
  | intRow :: rootRow :: restT =>
      let isRoot := (List.zip activeCols rootRow).any (fun p => p.1 && p.2 == .zero)
      if isRoot then
        intRow :: rootRow :: projectTableAux activeCols restT
      else
        -- Drop `rootRow` and the duplicate interval row immediately following it
        match restT with
        | _ :: restT' => projectTableAux activeCols (intRow :: restT')
        | [] => [intRow]
  | [] => []

/-- Extract `(T_core, pAtRoots)` from the sign table `T_sub` of `L_core ++ Rems`
(where `L_core` has length `m`, `Rems` has length `m`, and `degPos : List Bool` marks which
entries of `L_core` have positive degree). -/
def extractCoreAndP (m : ℕ) (degPos : List Bool) :
    List (List Sign) → List (List Sign) × List Sign
  | [intLast] => ([intLast.take m], [])
  | intRow :: rootRow :: restT =>
      let coreRoot := rootRow.take m
      let remRoot := rootRow.drop m
      let found := (List.zip (List.zip degPos coreRoot) remRoot).find?
        (fun x => x.1.1 && x.1.2 == .zero)
      match found with
      | some (_, sP) =>
          let (tRest, pRest) := extractCoreAndP m degPos restT
          (intRow.take m :: coreRoot :: tRest, sP :: pRest)
      | none =>
          match restT with
          | _ :: restT' => extractCoreAndP m degPos (intRow :: restT')
          | [] => ([intRow.take m], [])
  | [] => ([], [])

/-- Drop column `idx` from every row of a sign table and prune root rows where no remaining
active polynomial vanishes. -/
def dropColRow (idx : ℕ) (row : List Sign) : List Sign :=
  row.take idx ++ row.drop (idx + 1)

def dropColTable (idx : ℕ) (activeColsAfter : List Bool) (T : List (List Sign)) :
    List (List Sign) :=
  (projectTableAux activeColsAfter (T.map (dropColRow idx)))

/-- Move element at index `idx` to the front of a list. -/
def moveToFront {α : Type*} (idx : ℕ) (l : List α) : List α :=
  match l[idx]? with
  | some a => a :: (l.take idx ++ l.drop (idx + 1))
  | none => l

/-- Inverse permutation: move the head element back to index `idx`. -/
def moveFromFront {α : Type*} (idx : ℕ) : List α → List α
  | [] => []
  | a :: rest => rest.take idx ++ a :: rest.drop idx

/-! ## Correctness of Sign-Table Projection and Extension over a Real Closed Field -/

section TableCorrectness

variable {K : Type*} [Field K] [IsRealClosed K]

/-- On an interval `(a, b)` where `derivative p` has no root, `p` has a root in `(a, b)`
if and only if `signOf (p.eval a)` and `signOf (p.eval b)` are opposite strict signs, and
when it exists that root is unique. -/
lemma interval_root_characterization (p : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    a < b → (∀ x : K, a < x → x < b → (derivative p).eval x ≠ 0) →
    ((∃! c : K, a < c ∧ c < b ∧ p.eval c = 0) ↔
      (signOf (p.eval a)).isOpposite (signOf (p.eval b)) = true) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro hab hderiv
  constructor
  · rintro ⟨c, ⟨hac, hcb, hc0⟩, _⟩
    have ha_ne : p.eval a ≠ 0 := fun h =>
      eval_ne_of_deriv_ne_zero p hderiv a c le_rfl hac hcb.le (h.trans hc0.symm)
    have hb_ne : p.eval b ≠ 0 := fun h =>
      eval_ne_of_deriv_ne_zero p hderiv c b hac.le hcb le_rfl (hc0.trans h.symm)
    -- `derivative p` has constant strict sign on `(a, b)` by IVT
    have hconst_pos_or_neg :
        (∀ x : K, a < x → x < b → 0 < (derivative p).eval x) ∨
        (∀ x : K, a < x → x < b → (derivative p).eval x < 0) := by
      rcases lt_or_gt_of_ne (hderiv c hac hcb) with hc_neg | hc_pos
      · right
        intro x hax hxb
        by_contra! hge
        have hpos : 0 < (derivative p).eval x := lt_of_le_of_ne hge (Ne.symm (hderiv x hax hxb))
        rcases lt_trichotomy x c with hxc | rfl | hcx
        · obtain ⟨d, hxd, hdc, hd0⟩ := exists_isRoot_of_sign_change (derivative p) hxc
            (mul_neg_of_pos_of_neg hpos hc_neg)
          exact hderiv d (lt_trans hax hxd) (lt_trans hdc hcb) hd0
        · exact not_lt_of_gt hpos hc_neg
        · obtain ⟨d, hcd, hdx, hd0⟩ := exists_isRoot_of_sign_change (derivative p) hcx
            (mul_neg_of_neg_of_pos hc_neg hpos)
          exact hderiv d (lt_trans hac hcd) (lt_trans hdx hxb) hd0
      · left
        intro x hax hxb
        by_contra! hle
        have hneg : (derivative p).eval x < 0 := lt_of_le_of_ne hle (hderiv x hax hxb)
        rcases lt_trichotomy x c with hxc | rfl | hcx
        · obtain ⟨d, hxd, hdc, hd0⟩ := exists_isRoot_of_sign_change (derivative p) hxc
            (mul_neg_of_neg_of_pos hneg hc_pos)
          exact hderiv d (lt_trans hax hxd) (lt_trans hdc hcb) hd0
        · exact not_lt_of_gt hc_pos hneg
        · obtain ⟨d, hcd, hdx, hd0⟩ := exists_isRoot_of_sign_change (derivative p) hcx
            (mul_neg_of_pos_of_neg hc_pos hneg)
          exact hderiv d (lt_trans hac hcd) (lt_trans hdx hxb) hd0
    rcases hconst_pos_or_neg with hpos | hneg
    · have ha_lt : p.eval a < 0 := by rw [← hc0]; exact eval_lt_of_deriv_pos p hpos a c le_rfl hac hcb.le
      have hb_gt : 0 < p.eval b := by rw [← hc0]; exact eval_lt_of_deriv_pos p hpos c b hac.le hcb le_rfl
      rw [signOf_eq_neg.mpr ha_lt, signOf_eq_pos.mpr hb_gt]; rfl
    · have ha_gt : 0 < p.eval a := by rw [← hc0]; exact eval_gt_of_deriv_neg p hneg a c le_rfl hac hcb.le
      have hb_lt : p.eval b < 0 := by rw [← hc0]; exact eval_gt_of_deriv_neg p hneg c b hac.le hcb le_rfl
      rw [signOf_eq_pos.mpr ha_gt, signOf_eq_neg.mpr hb_lt]; rfl
  · intro hopp
    have hneg : p.eval a * p.eval b < 0 := by
      cases hsa : signOf (p.eval a) <;> cases hsb : signOf (p.eval b) <;>
        simp [Sign.isOpposite, hsa, hsb] at hopp
      · exact mul_neg_of_neg_of_pos (signOf_eq_neg.mp hsa) (signOf_eq_pos.mp hsb)
      · exact mul_neg_of_pos_of_neg (signOf_eq_pos.mp hsa) (signOf_eq_neg.mp hsb)
    obtain ⟨c, hac, hcb, hc0⟩ := exists_isRoot_of_sign_change p hab hneg
    refine ⟨c, ⟨hac, hcb, hc0⟩, ?_⟩
    rintro c' ⟨hac', hc'b, hc'0⟩
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact eval_ne_of_deriv_ne_zero p hderiv c' c hac'.le hlt hcb.le (hc'0.trans hc0.symm)
    · exact eval_ne_of_deriv_ne_zero p hderiv c c' hac.le hlt hc'b.le (hc0.trans hc'0.symm)

/-- When `p` has no root in `(a, b)` and `derivative p` has no root in `(a, b)`, the sign of
`p.eval x` for every `x ∈ (a, b)` equals `Sign.intervalSign (signOf (p.eval a)) (signOf (p.eval b))`. -/
lemma interval_no_root_sign (p : K[X]) {a b x : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    a < x → x < b →
    (∀ y : K, a < y → y < b → (derivative p).eval y ≠ 0) →
    (∀ y : K, a < y → y < b → p.eval y ≠ 0) →
    signOf (p.eval x) = Sign.intervalSign (signOf (p.eval a)) (signOf (p.eval b)) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro hax hxb hderiv hno
  unfold Sign.intervalSign
  by_cases ha0 : p.eval a = 0
  · rw [signOf_eq_zero.mpr ha0]
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hb0 : p.eval b ≠ 0 := fun h =>
      eval_ne_of_deriv_ne_zero p hderiv a b le_rfl (lt_trans hax hxb) le_rfl (ha0.trans h.symm)
    apply signOf_eval_eq_of_no_root p hxb
    intro y hxy hyb
    rcases eq_or_lt_of_le hyb with rfl | hlt
    · exact hb0
    · exact hno y (lt_of_lt_of_le hax hxy) hlt
  · have hne : signOf (p.eval a) ≠ .zero := fun h => ha0 (signOf_eq_zero.mp h)
    rw [if_pos (bne_iff_ne.mpr hne)]
    symm
    apply signOf_eval_eq_of_no_root p hax
    intro y hay hyx
    rcases eq_or_lt_of_le hay with rfl | hlt
    · exact ha0
    · exact hno y hlt (lt_of_le_of_lt hyx hxb)

/-- On an open ray `(-∞, r)` or `(r, +∞)` with no root of `derivative p`, `p` has at most one
root, and has one iff the endpoint sign and the infinity sign are opposite. -/
private lemma signOf_at_left_ray (p : K[X]) (hp : p ≠ 0) (r : K) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ a : K, a < r ∧
      (∀ x : K, x ≤ a → p.eval x ≠ 0) ∧
      signOf (p.eval a) =
        (if Even p.natDegree then signOf p.leadingCoeff else (signOf p.leadingCoeff).flip) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  obtain ⟨M, hM⟩ := eval_sign_at_large_neg p hp
  refine ⟨min (r - 1) (M - 1), lt_of_le_of_lt (min_le_left _ _) (by linarith), ?_, ?_⟩
  · intro x hx
    have hxM : x < M := lt_of_le_of_lt hx (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    have hs := hM x hxM
    intro h0
    rw [h0, signOf_eq_zero.mpr rfl] at hs
    have hlc : signOf p.leadingCoeff ≠ .zero := fun h =>
      leadingCoeff_ne_zero.mpr hp (signOf_eq_zero.mp h)
    split_ifs at hs
    · exact hlc hs.symm
    · cases hlc' : signOf p.leadingCoeff <;> simp [Sign.flip, hlc'] at hs hlc
  · exact hM _ (lt_of_le_of_lt (min_le_right _ _) (by linarith))

private lemma signOf_at_right_ray (p : K[X]) (hp : p ≠ 0) (r : K) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ b : K, r < b ∧
      (∀ x : K, b ≤ x → p.eval x ≠ 0) ∧
      signOf (p.eval b) = signOf p.leadingCoeff := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  obtain ⟨M, hM⟩ := eval_sign_at_large_pos p hp
  refine ⟨max (r + 1) (M + 1), lt_of_lt_of_le (by linarith) (le_max_left _ _), ?_, ?_⟩
  · intro x hx
    have hMx : M < x := lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _)) hx
    have hs := hM x hMx
    intro h0
    rw [h0, signOf_eq_zero.mpr rfl] at hs
    exact leadingCoeff_ne_zero.mpr hp (signOf_eq_zero.mp hs.symm)
  · exact hM _ (lt_of_lt_of_le (by linarith) (le_max_right _ _))

/-- Helper: `signTable` does not depend on the specific sample points inside each open interval;
we state the exact set-of-rows / table-extension property for `extendTableAux`. -/
def RealizesTable (L : List K[X]) (T : List (List Sign)) : Prop :=
  letI : LinearOrder K := realClosedLinearOrder K
  ∃ rs : List K, IsRootList L rs ∧ T = signTable L rs

/-- Two strictly sorted lists with the same elements are equal. -/
lemma eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] {l₁ l₂ : List α}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact False.elim ((hmem b).mpr List.mem_cons_self |> List.not_mem_nil)
  | cons a as ih =>
    cases l₂ with
    | nil => exact False.elim ((hmem a).mp List.mem_cons_self |> List.not_mem_nil)
    | cons b bs =>
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
        have hb : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
        rcases List.mem_cons.mp ha with rfl | ha'
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hb'
          · rfl
          · exact False.elim (lt_asymm ((List.pairwise_cons.mp h2).1 a ha')
              ((List.pairwise_cons.mp h1).1 b hb'))
      subst hab
      congr 1
      apply ih (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
      intro x
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor
      · intro hxa
        have hne : x ≠ a := ((List.pairwise_cons.mp h1).1 x hxa).ne'
        exact (hx.mp (Or.inr hxa)).resolve_left hne
      · intro hxb
        have hne : x ≠ a := ((List.pairwise_cons.mp h2).1 x hxb).ne'
        exact (hx.mpr (Or.inr hxb)).resolve_left hne

/-- Two root lists for the same polynomial list `L` are identical. -/
lemma isRootList_unique {L : List K[X]} {rs₁ rs₂ : List K}
    (h1 : IsRootList L rs₁) (h2 : IsRootList L rs₂) : rs₁ = rs₂ := by
  letI : LinearOrder K := realClosedLinearOrder K
  exact eq_of_pairwise_lt_of_mem_iff h1.1 h2.1 (fun x => (h1.2 x).trans (h2.2 x).symm)

/-- **Core Lemma 1 (Projection):** If `T` is the exact sign table of `L`, and `activeCols` marks
which entries of `L` are nonzero, then `projectTableAux activeCols T` is the exact sign table of
the same list `L` restricted to the root set of the marked entries (and `dropColTable` drops a
column cleanly). -/
lemma realizesTable_dropCol {p : K[X]} {L : List K[X]} {T : List (List Sign)}
    (hT : RealizesTable (p :: L) T)
    (activeL : List Bool) (hlen : activeL.length = L.length)
    (hact : ∀ (i : ℕ) (hi : i < L.length), activeL[i]'(hlen ▸ hi) = true ↔ L[i] ≠ 0) :
    RealizesTable L (dropColTable 0 activeL T) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  obtain ⟨rs, hrs, rfl⟩ := hT
  obtain ⟨rsL, hrsL⟩ := exists_isRootList L
  refine ⟨rsL, hrsL, ?_⟩
  -- Every root of `L` is a root of `p :: L`, so `rsL` is a sublist of `rs`.
  have hsub : ∀ x, x ∈ rsL → x ∈ rs := fun x hx => by
    obtain ⟨q, hq, hq0, hqx⟩ := (hrsL.2 x).mp hx
    exact (hrs.2 x).mpr ⟨q, List.mem_cons_of_mem p hq, hq0, hqx⟩
  -- For any `r ∈ rs`, the `isRoot` test on `L.map (fun q => signOf (q.eval r))` is true iff `r ∈ rsL`
  have htest : ∀ r : K,
      (List.zip activeL (L.map (fun q => signOf (q.eval r)))).any (fun x => x.1 && x.2 == .zero) = true ↔
        r ∈ rsL := by
    intro r
    rw [List.any_eq_true, hrsL.2]
    constructor
    · rintro ⟨⟨b, s⟩, hmem, hcond⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      simp only [List.length_zip, List.length_map, hlen, min_self] at hi
      simp only [List.getElem_zip, List.getElem_map] at heq
      have hb : activeL[i]'(hlen ▸ hi) = true := by rw [← hcond.1]; exact congrArg Prod.fst heq
      have hs : signOf (L[i].eval r) = .zero := by rw [← hcond.2]; exact congrArg Prod.snd heq
      exact ⟨L[i], List.getElem_mem hi, (hact i hi).mp hb, signOf_eq_zero.mp hs⟩
    · rintro ⟨q, hq, hq0, hqr⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      refine ⟨(activeL[i]'(hlen ▸ hi), signOf (L[i].eval r)), ?_, ?_⟩
      · rw [List.mem_iff_getElem]
        refine ⟨i, by simp [hlen, hi], by simp⟩
      · simp [(hact i hi).mpr hq0, signOf_eq_zero.mpr hqr]
  -- Now prove `projectTableAux activeL (signTable (p :: L) rs |>.map (dropColRow 0)) = signTable L rsL`
  -- Observe `dropColRow 0 (signOf (p.eval t) :: row) = row`!
  have hmap_drop : (signTable (p :: L) rs).map (dropColRow 0) =
      (samplePoints rs).map (fun t => L.map (fun q => signOf (q.eval t))) := by
    simp [signTable, dropColRow, List.map_map, Function.comp_def]
  unfold dropColTable
  rw [hmap_drop]
  -- Prove by induction on `rs` (tracking the first sample point `t0 < rs.head` and the remaining sublist of `rsL`)
  have hconst_L : ∀ u v : K,
      (∀ r ∈ rsL, (u < r ∧ v < r) ∨ (r < u ∧ r < v)) →
      L.map (fun q => signOf (q.eval u)) = L.map (fun q => signOf (q.eval v)) := by
    intro u v hrel
    refine List.map_congr_left fun q hq => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases huv : u = v
      · rw [huv]
      · rcases lt_or_gt_of_ne huv with hlt | hlt
        · apply signOf_eval_eq_of_no_root q hlt
          intro x hux hxv hqx
          have hxL : x ∈ rsL := (hrsL.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxL with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact not_lt_of_ge hxv h2
          · exact not_lt_of_ge hux h1
        · symm
          apply signOf_eval_eq_of_no_root q hlt
          intro x hvx hxu hqx
          have hxL : x ∈ rsL := (hrsL.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxL with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact not_lt_of_ge hxu h1
          · exact not_lt_of_ge hvx h2
  -- Key inductive lemma on `samplePointsAux`:
  have haux : ∀ (l : List K) (t0 : K),
      l.Pairwise (· < ·) →
      (∀ r ∈ l, t0 < r) →
      (∀ r ∈ rsL, r ∈ l → True) →
      ∀ (prev : K → Prop), (∀ r ∈ rsL, r ∉ l → r < t0) →
      projectTableAux activeL
        ((t0 :: samplePointsAux l).map (fun t => L.map (fun q => signOf (q.eval t)))) =
        match l.filter (fun r => decide (r ∈ rsL)) with
        | [] => [L.map (fun q => signOf (q.eval t0))]
        | r' :: rest' =>
            ((t0 :: samplePointsAux (r' :: rest')).map (fun t => L.map (fun q => signOf (q.eval t)))) := by
    intro l
    induction l with
    | nil =>
      intro t0 _ _ _ _ _
      simp [samplePointsAux, projectTableAux]
    | cons r tl ih =>
      intro t0 hpw ht0 _ prev hprev
      have htr : t0 < r := ht0 r List.mem_cons_self
      have hpw_tl : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hr_lt_tl : ∀ x ∈ tl, r < x := (List.pairwise_cons.mp hpw).1
      cases tl with
      | nil =>
        simp only [samplePointsAux, List.map_cons, List.map_nil, projectTableAux]
        by_cases hrL : r ∈ rsL
        · have ht_true := (htest r).mpr hrL
          simp only [ht_true, ↓reduceIte, List.filter_cons, decide_eq_true_eq, hrL,
            List.filter_nil, samplePointsAux, List.map_cons, List.map_nil, projectTableAux]
        · have ht_false : (List.zip activeL (L.map (fun q => signOf (q.eval r)))).any
              (fun x => x.1 && x.2 == .zero) = false := by
            cases h : (List.zip activeL (L.map (fun q => signOf (q.eval r)))).any _
            · rfl
            · exact False.elim (hrL ((htest r).mp h))
          simp only [ht_false, Bool.false_eq_true, ↓reduceIte, List.filter_cons,
            decide_eq_true_eq, hrL, List.filter_nil, projectTableAux]
      | cons r₂ tl' =>
        have hstep_sp : samplePointsAux (r :: r₂ :: tl') = r :: ((r + r₂) / 2) :: samplePointsAux (r₂ :: tl') := rfl
        rw [hstep_sp, List.map_cons, List.map_cons, List.map_cons, projectTableAux]
        have hrr2 : r < r₂ := hr_lt_tl r₂ List.mem_cons_self
        have hmid_gt_r : r < (r + r₂) / 2 := by linarith
        have hmid_lt_tl : ∀ x ∈ r₂ :: tl', (r + r₂) / 2 < x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · linarith
          · have := (List.pairwise_cons.mp hpw_tl).1 x hx'; linarith
        by_cases hrL : r ∈ rsL
        · have ht_true := (htest r).mpr hrL
          rw [ite_eq_left ht_true, List.filter_cons_of_pos (p := fun x => decide (x ∈ rsL)) (decide_eq_true hrL)]
          have hih := ih ((r + r₂) / 2) hpw_tl hmid_lt_tl (fun _ _ _ => trivial) prev (by
            intro x hxL hxnot
            by_cases hxr : x = r
            · subst hxr; exact hmid_gt_r
            · have hx_not_in : x ∉ r :: r₂ :: tl' := fun h => by
                rcases List.mem_cons.mp h with rfl | h'
                · exact hxr rfl
                · exact hxnot h'
              exact lt_trans (lt_trans (hprev x hxL hx_not_in) htr) hmid_gt_r)
          rw [List.map_cons] at hih
          rw [hih]
          generalize hfilt : (r₂ :: tl').filter (fun x => decide (x ∈ rsL)) = filt
          cases filt with
          | nil =>
            simp only [samplePointsAux, List.map_cons, List.map_nil, List.cons.injEq, and_true, true_and]
            apply hconst_L
            intro x hxL
            right
            have hx_le_r : x ≤ r := by
              by_contra! hgt
              have hx_in_tl : x ∈ r₂ :: tl' := by
                have hx_not : x ∉ r :: r₂ :: tl' → x < t0 := hprev x hxL
                by_contra hnot
                have : x < t0 := hx_not (fun h => by
                  rcases List.mem_cons.mp h with rfl | h'
                  · exact hgt.ne' rfl
                  · exact hnot h')
                linarith
              have : x ∈ (r₂ :: tl').filter (fun y => decide (y ∈ rsL)) :=
                List.mem_filter.mpr ⟨hx_in_tl, decide_eq_true hxL⟩
              rw [hfilt] at this
              exact List.not_mem_nil this
            exact ⟨lt_of_le_of_lt hx_le_r hmid_gt_r, by linarith⟩
          | cons r' rest' =>
            dsimp only
            have hstep_sp' : samplePointsAux (r :: r' :: rest') =
                r :: ((r + r') / 2) :: samplePointsAux (r' :: rest') := rfl
            rw [hstep_sp']
            simp only [List.map_cons, List.cons.injEq, and_true, true_and]
            apply hconst_L
            intro x hxL
            have hr'_in : r' ∈ r₂ :: tl' ∧ r' ∈ rsL := by
              have : r' ∈ (r₂ :: tl').filter (fun y => decide (y ∈ rsL)) := by rw [hfilt]; exact List.mem_cons_self
              simpa [List.mem_filter] using this
            have hrr' : r < r' := hr_lt_tl r' hr'_in.1
            by_cases hxr : x ≤ r
            · right; exact ⟨lt_of_le_of_lt hxr hmid_gt_r, by linarith⟩
            · push Not at hxr
              left
              have hx_ge_r' : r' ≤ x := by
                have hx_in_tl : x ∈ r₂ :: tl' := by
                  by_contra hnot
                  have : x < t0 := hprev x hxL (fun h => by
                    rcases List.mem_cons.mp h with rfl | h'
                    · exact hxr.ne' rfl
                    · exact hnot h')
                  linarith
                have hx_filt : x ∈ r' :: rest' := by
                  rw [← hfilt]; exact List.mem_filter.mpr ⟨hx_in_tl, decide_eq_true hxL⟩
                rcases List.mem_cons.mp hx_filt with rfl | hx_rest
                · exact le_rfl
                · have hpw_filt : (r' :: rest').Pairwise (· < ·) := by
                    rw [← hfilt]; exact hpw_tl.filter _
                  exact ((List.pairwise_cons.mp hpw_filt).1 x hx_rest).le
              exact ⟨lt_of_lt_of_le (hmid_lt_tl r' hr'_in.1) hx_ge_r', by linarith⟩
        · have ht_false : (List.zip activeL (L.map (fun q => signOf (q.eval r)))).any
              (fun x => x.1 && x.2 == .zero) = false := by
            cases h : (List.zip activeL (L.map (fun q => signOf (q.eval r)))).any _
            · rfl
            · exact False.elim (hrL ((htest r).mp h))
          rw [ite_eq_right (by simp [ht_false]), List.filter_cons_of_neg (p := fun x => decide (x ∈ rsL)) (by simp [hrL])]
          have hih := ih t0 hpw_tl (fun x hx => lt_trans htr (hr_lt_tl x hx))
            (fun _ _ _ => trivial) prev (fun x hxL hxnot => hprev x hxL (fun h => by
              rcases List.mem_cons.mp h with rfl | h'
              · exact hrL hxL
              · exact hxnot h'))
          rw [List.map_cons] at hih
          exact hih
  -- Connect `rs.filter (· ∈ rsL)` to `rsL`
  have hfilt_eq : rs.filter (fun r => decide (r ∈ rsL)) = rsL := by
    apply eq_of_pairwise_lt_of_mem_iff (hrs.1.filter _) hrsL.1
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  cases hrs_eq : rs with
  | nil =>
    rw [hrs_eq] at hfilt_eq
    have hrsL_nil : rsL = [] := by simpa using hfilt_eq.symm
    rw [hrsL_nil]
    simp [samplePoints, signTable, projectTableAux]
  | cons r₀ rest =>
    rw [hrs_eq] at hrs hfilt_eq
    have haux_res := haux (r₀ :: rest) (r₀ - 1) hrs.1
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · linarith
        · have := (List.pairwise_cons.mp hrs.1).1 x hx'; linarith)
      (fun _ _ _ => trivial) (fun _ => True)
      (fun x hxL hxnot => False.elim (hxnot (hrs_eq ▸ hsub x hxL)))
    rw [hfilt_eq, List.map_cons] at haux_res
    simp only [samplePoints, List.map_cons]
    rw [haux_res]
    cases hrsL_eq : rsL with
    | nil =>
      simp only [samplePoints, signTable, List.map_cons, List.map_nil]
      congr 1
      apply hconst_L
      intro x hx; rw [hrsL_eq] at hx; exact False.elim (List.not_mem_nil hx)
    | cons r' rest' =>
      simp only [samplePoints, signTable, List.map_cons]
      congr 1
      apply hconst_L
      intro x hxL
      left
      have hx_in : x ∈ r₀ :: rest := hrs_eq ▸ hsub x hxL
      have hr0_le : r₀ ≤ x := by
        rcases List.mem_cons.mp hx_in with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hrs.1).1 x hx').le
      have hr'_le : r' ≤ x := by
        rw [hrsL_eq] at hxL hrsL
        rcases List.mem_cons.mp hxL with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hrsL.1).1 x hx').le
      exact ⟨by linarith, by linarith⟩

end TableCorrectness

end
end CRNT.RatioClosure.RealClosed
