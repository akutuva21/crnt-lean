import CRNT.Design.CohenHormanderElim

/-!
# Main Cohen–Hörmander Sign-Table Extension and Multi-Variable Quantifier Elimination

Proves:
1. `realizesTable_extractCoreAndP`: correctness of extracting `(T_core, pAtRoots)` from `L_core ++ Rems`.
2. `realizesTable_extendTableAux`: correctness of inserting `p` into the sign table of `derivative p :: L'`.
3. `exists_signTable_cover`: finite quantifier-free sign-table cover for any list of parametric polynomials.
4. `exists_one_var_qe` & `exists_elim_fin`: full quantifier elimination and `K`-to-`ℝ` transfer.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial

noncomputable section

section CoreAndExtend

variable {K : Type*} [Field K] [IsRealClosed K]

/-- **Core Lemma 2 (Extraction of `T_core` and `pAtRoots`):**
Given `L_core` of length `m`, `Rems` of length `m`, and `p : K[X]` such that at every root `r` of
any `q = L_core[i]` with `q.natDegree > 0` we have `signOf (p.eval r) = signOf (Rems[i].eval r)`,
`extractCoreAndP m degPos T_sub` recovers the exact sign table of `L_core` together with
`rs_core.map (fun r => signOf (p.eval r))`. -/
lemma realizesTable_extractCoreAndP {p : K[X]} {L_core Rems : List K[X]}
    {T_sub : List (List Sign)} (hT : RealizesTable (L_core ++ Rems) T_sub)
    (hlen : Rems.length = L_core.length)
    (degPos : List Bool) (hdlen : degPos.length = L_core.length)
    (hdegPos : ∀ (i : ℕ) (hi : i < L_core.length),
      degPos[i]'(hdlen ▸ hi) = true ↔ 0 < L_core[i].natDegree)
    (hrem_sign : ∀ (i : ℕ) (hi : i < L_core.length) (r : K),
      0 < L_core[i].natDegree → L_core[i].eval r = 0 →
      @signOf K (realClosedLinearOrder K) _ (p.eval r) =
        @signOf K (realClosedLinearOrder K) _ ((Rems[i]'(hlen ▸ hi)).eval r)) :
    letI : LinearOrder K := realClosedLinearOrder K
    ∃ rs_core : List K, IsRootList L_core rs_core ∧
      extractCoreAndP L_core.length degPos T_sub =
        (signTable L_core rs_core, rs_core.map (fun r => signOf (p.eval r))) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  obtain ⟨rs, hrs, rfl⟩ := hT
  obtain ⟨rs_core, hrs_core⟩ := exists_isRootList L_core
  refine ⟨rs_core, hrs_core, ?_⟩
  have hsub : ∀ x, x ∈ rs_core → x ∈ rs := fun x hx => by
    obtain ⟨q, hq, hq0, hqx⟩ := (hrs_core.2 x).mp hx
    exact (hrs.2 x).mpr ⟨q, List.mem_append_left Rems hq, hq0, hqx⟩
  -- For any `r : K`, `found` on `row = (L_core ++ Rems).map (signOf ∘ eval r)` finds `some (_, signOf (p.eval r))`
  -- iff `r ∈ rs_core`, and `none` iff `r ∉ rs_core`.
  have hfind_none : ∀ r : K, r ∉ rs_core →
      (List.zip (List.zip degPos (((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length))
        (((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length)).find?
        (fun x => x.1.1 && x.1.2 == .zero) = none := by
    intro r hr_not
    rw [List.find?_eq_none]
    intro x hx
    simp only [Bool.and_eq_true, beq_iff_eq, not_and]
    intro hb hs
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hx
    have hlen_zip : (List.zip (List.zip degPos (((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length))
        (((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length)).length = L_core.length := by
      simp [hdlen, hlen]
    have hi' : i < L_core.length := hlen_zip ▸ hi
    have htake : ((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length =
        L_core.map (fun q => signOf (q.eval r)) := by
      rw [List.map_append, List.take_left' (by simp)]
    have hdrop : ((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length =
        Rems.map (fun q => signOf (q.eval r)) := by
      rw [List.map_append, List.drop_left' (by simp)]
    have hx_eq : x = ((degPos[i]'(hdlen ▸ hi'), signOf (L_core[i].eval r)),
        signOf ((Rems[i]'(hlen ▸ hi')).eval r)) := by
      rw [← heq]
      simp [htake, hdrop]
    rw [hx_eq] at hb hs
    have hdeg_pos : 0 < L_core[i].natDegree := (hdegPos i hi').mp hb
    have hne0 : L_core[i] ≠ 0 := by intro h0; simp [h0] at hdeg_pos
    exact hr_not ((hrs_core.2 r).mpr ⟨L_core[i], List.getElem_mem hi', hne0, signOf_eq_zero.mp hs⟩)
  have hfind_some : ∀ r : K, r ∈ rs_core →
      ∃ b : Bool × Sign,
        (List.zip (List.zip degPos (((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length))
          (((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length)).find?
          (fun x => x.1.1 && x.1.2 == .zero) = some (b, signOf (p.eval r)) := by
    intro r hr
    have htake : ((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length =
        L_core.map (fun q => signOf (q.eval r)) := by
      rw [List.map_append, List.take_left' (by simp)]
    have hdrop : ((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length =
        Rems.map (fun q => signOf (q.eval r)) := by
      rw [List.map_append, List.drop_left' (by simp)]
    set Z := List.zip (List.zip degPos (((L_core ++ Rems).map (fun q => signOf (q.eval r))).take L_core.length))
      (((L_core ++ Rems).map (fun q => signOf (q.eval r))).drop L_core.length)
    cases hfind : Z.find? (fun x => x.1.1 && x.1.2 == .zero) with
    | none =>
      exfalso
      obtain ⟨q, hq, hq0, hqr⟩ := (hrs_core.2 r).mp hr
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
      have hdeg_pos : 0 < L_core[i].natDegree := by
        by_contra! h0
        have heqC := eq_C_of_natDegree_eq_zero (Nat.le_zero.mp h0)
        rw [heqC, eval_C] at hqr
        exact hq0 (by rw [heqC, hqr, map_zero])
      have hmem : ((degPos[i]'(hdlen ▸ hi), signOf (L_core[i].eval r)),
          signOf ((Rems[i]'(hlen ▸ hi)).eval r)) ∈ Z := by
        rw [List.mem_iff_getElem]
        refine ⟨i, by simp [Z, htake, hdrop, hdlen, hlen, hi], by simp [Z, htake, hdrop]⟩
      have hfalse := List.find?_eq_none.mp hfind _ hmem
      simp [(hdegPos i hi).mpr hdeg_pos, signOf_eq_zero.mpr hqr] at hfalse
    | some x =>
      have hmem : x ∈ Z := List.mem_of_find?_eq_some hfind
      have hcond := List.find?_some hfind
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp hmem
      have hi' : i < L_core.length := by simpa [Z, htake, hdrop, hdlen, hlen] using hi
      have hx_eq : x = ((degPos[i]'(hdlen ▸ hi'), signOf (L_core[i].eval r)),
          signOf ((Rems[i]'(hlen ▸ hi')).eval r)) := by
        rw [← heq]; simp [Z, htake, hdrop]
      rw [hx_eq] at hcond ⊢
      have hdeg_pos : 0 < L_core[i].natDegree := (hdegPos i hi').mp hcond.1
      have hqr : L_core[i].eval r = 0 := signOf_eq_zero.mp hcond.2
      have hsp := hrem_sign i hi' r hdeg_pos hqr
      exact ⟨x.1, by rw [hx_eq, ← hsp]⟩
  -- Helper: constancy of `L_core` on intervals disjoint from `rs_core`
  have hconst : ∀ u v : K,
      (∀ r ∈ rs_core, (u < r ∧ v < r) ∨ (r < u ∧ r < v)) →
      L_core.map (fun q => signOf (q.eval u)) = L_core.map (fun q => signOf (q.eval v)) := by
    intro u v hrel
    refine List.map_congr_left fun q hq => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases huv : u = v
      · rw [huv]
      · rcases lt_or_gt_of_ne huv with hlt | hlt
        · apply signOf_eval_eq_of_no_root q hlt
          intro x hux hxv hqx
          have hxL : x ∈ rs_core := (hrs_core.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxL with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact not_lt_of_ge hxv h2
          · exact not_lt_of_ge hux h1
        · symm
          apply signOf_eval_eq_of_no_root q hlt
          intro x hvx hxu hqx
          have hxL : x ∈ rs_core := (hrs_core.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxL with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact not_lt_of_ge hxu h1
          · exact not_lt_of_ge hvx h2
  have htake_eq : ∀ t : K, ((L_core ++ Rems).map (fun q => signOf (q.eval t))).take L_core.length =
      L_core.map (fun q => signOf (q.eval t)) := fun t => by
    rw [List.map_append, List.take_left' (by simp)]
  -- Inductive proof along `samplePointsAux`
  have haux : ∀ (l : List K) (t0 : K),
      l.Pairwise (· < ·) →
      (∀ r ∈ l, t0 < r) →
      (∀ r ∈ rs_core, r ∉ l → r < t0) →
      extractCoreAndP L_core.length degPos
        ((t0 :: samplePointsAux l).map (fun t => (L_core ++ Rems).map (fun q => signOf (q.eval t)))) =
        match l.filter (fun r => decide (r ∈ rs_core)) with
        | [] => ([L_core.map (fun q => signOf (q.eval t0))], [])
        | r' :: rest' =>
            (((t0 :: samplePointsAux (r' :: rest')).map (fun t => L_core.map (fun q => signOf (q.eval t)))),
             (r' :: rest').map (fun r => signOf (p.eval r))) := by
    intro l
    induction l with
    | nil =>
      intro t0 _ _ _
      simp [samplePointsAux, extractCoreAndP, htake_eq]
    | cons r tl ih =>
      intro t0 hpw ht0 hprev
      have htr : t0 < r := ht0 r List.mem_cons_self
      have hpw_tl : tl.Pairwise (· < ·) := (List.pairwise_cons.mp hpw).2
      have hr_lt_tl : ∀ x ∈ tl, r < x := (List.pairwise_cons.mp hpw).1
      cases tl with
      | nil =>
        simp only [samplePointsAux, List.map_cons, List.map_nil, extractCoreAndP]
        by_cases hrC : r ∈ rs_core
        · obtain ⟨b, hfs⟩ := hfind_some r hrC
          rw [hfs, List.filter_cons_of_pos (p := fun x => decide (x ∈ rs_core)) (decide_eq_true hrC)]
          simp [extractCoreAndP, htake_eq, samplePointsAux]
        · rw [hfind_none r hrC, List.filter_cons_of_neg (p := fun x => decide (x ∈ rs_core)) (by simp [hrC])]
          simp [extractCoreAndP, htake_eq]
      | cons r₂ tl' =>
        have hstep_sp : samplePointsAux (r :: r₂ :: tl') = r :: ((r + r₂) / 2) :: samplePointsAux (r₂ :: tl') := rfl
        rw [hstep_sp, List.map_cons, List.map_cons, List.map_cons, extractCoreAndP]
        have hrr2 : r < r₂ := hr_lt_tl r₂ List.mem_cons_self
        have hmid_gt_r : r < (r + r₂) / 2 := by linarith
        have hmid_lt_tl : ∀ x ∈ r₂ :: tl', (r + r₂) / 2 < x := by
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · linarith
          · have := (List.pairwise_cons.mp hpw_tl).1 x hx'; linarith
        by_cases hrC : r ∈ rs_core
        · obtain ⟨b, hfs⟩ := hfind_some r hrC
          rw [hfs, List.filter_cons_of_pos (p := fun x => decide (x ∈ rs_core)) (decide_eq_true hrC)]
          have hih := ih ((r + r₂) / 2) hpw_tl hmid_lt_tl (by
            intro x hxC hxnot
            by_cases hxr : x = r
            · subst hxr; exact hmid_gt_r
            · have hx_not_in : x ∉ r :: r₂ :: tl' := fun h => by
                rcases List.mem_cons.mp h with rfl | h'
                · exact hxr rfl
                · exact hxnot h'
              exact lt_trans (lt_trans (hprev x hxC hx_not_in) htr) hmid_gt_r)
          rw [List.map_cons] at hih
          dsimp only
          rw [hih, htake_eq, htake_eq]
          generalize hfilt : (r₂ :: tl').filter (fun x => decide (x ∈ rs_core)) = filt
          cases filt with
          | nil =>
            simp only [samplePointsAux, List.map_cons, List.map_nil, Prod.mk.injEq,
              List.cons.injEq, true_and, and_true]
            apply hconst
            intro x hxC
            right
            have hx_le_r : x ≤ r := by
              by_contra! hgt
              have hx_in_tl : x ∈ r₂ :: tl' := by
                by_contra hnot
                have : x < t0 := hprev x hxC (fun h => by
                  rcases List.mem_cons.mp h with rfl | h'
                  · exact hgt.ne' rfl
                  · exact hnot h')
                linarith
              have : x ∈ (r₂ :: tl').filter (fun y => decide (y ∈ rs_core)) :=
                List.mem_filter.mpr ⟨hx_in_tl, decide_eq_true hxC⟩
              rw [hfilt] at this
              exact List.not_mem_nil this
            exact ⟨lt_of_le_of_lt hx_le_r hmid_gt_r, by linarith⟩
          | cons r' rest' =>
            dsimp only
            have hstep_sp' : samplePointsAux (r :: r' :: rest') =
                r :: ((r + r') / 2) :: samplePointsAux (r' :: rest') := rfl
            rw [hstep_sp']
            simp only [List.map_cons, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
            apply hconst
            intro x hxC
            have hr'_in : r' ∈ r₂ :: tl' ∧ r' ∈ rs_core := by
              have : r' ∈ (r₂ :: tl').filter (fun y => decide (y ∈ rs_core)) := by rw [hfilt]; exact List.mem_cons_self
              simpa [List.mem_filter] using this
            have hrr' : r < r' := hr_lt_tl r' hr'_in.1
            by_cases hxr : x ≤ r
            · right; exact ⟨lt_of_le_of_lt hxr hmid_gt_r, by linarith⟩
            · push Not at hxr
              left
              have hx_ge_r' : r' ≤ x := by
                have hx_in_tl : x ∈ r₂ :: tl' := by
                  by_contra hnot
                  have : x < t0 := hprev x hxC (fun h => by
                    rcases List.mem_cons.mp h with rfl | h'
                    · exact hxr.ne' rfl
                    · exact hnot h')
                  linarith
                have hx_filt : x ∈ r' :: rest' := by
                  rw [← hfilt]; exact List.mem_filter.mpr ⟨hx_in_tl, decide_eq_true hxC⟩
                rcases List.mem_cons.mp hx_filt with rfl | hx_rest
                · exact le_rfl
                · have hpw_filt : (r' :: rest').Pairwise (· < ·) := by
                    rw [← hfilt]; exact hpw_tl.filter _
                  exact ((List.pairwise_cons.mp hpw_filt).1 x hx_rest).le
              exact ⟨lt_of_lt_of_le (hmid_lt_tl r' hr'_in.1) hx_ge_r', by linarith⟩
        · rw [hfind_none r hrC, List.filter_cons_of_neg (p := fun x => decide (x ∈ rs_core)) (by simp [hrC])]
          have hih := ih t0 hpw_tl (fun x hx => lt_trans htr (hr_lt_tl x hx)) (fun x hxC hxnot =>
            hprev x hxC (fun h => by
              rcases List.mem_cons.mp h with rfl | h'
              · exact hrC hxC
              · exact hxnot h'))
          rw [List.map_cons] at hih
          exact hih
  have hfilt_eq : rs.filter (fun r => decide (r ∈ rs_core)) = rs_core := by
    apply eq_of_pairwise_lt_of_mem_iff (hrs.1.filter _) hrs_core.1
    intro x
    simp only [List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨hsub x h, h⟩⟩
  cases hrs_eq : rs with
  | nil =>
    rw [hrs_eq] at hfilt_eq
    have hrsC_nil : rs_core = [] := by simpa using hfilt_eq.symm
    rw [hrsC_nil]
    simp [samplePoints, signTable, extractCoreAndP, htake_eq]
  | cons r₀ rest =>
    rw [hrs_eq] at hrs hfilt_eq
    have haux_res := haux (r₀ :: rest) (r₀ - 1) hrs.1
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · linarith
        · have := (List.pairwise_cons.mp hrs.1).1 x hx'; linarith)
      (fun x hxC hxnot => False.elim (hxnot (hrs_eq ▸ hsub x hxC)))
    rw [hfilt_eq, List.map_cons] at haux_res
    simp only [signTable, samplePoints, List.map_cons]
    rw [haux_res]
    cases hrsC_eq : rs_core with
    | nil =>
      simp only [samplePoints, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq,
        and_true]
      apply hconst
      intro x hx; rw [hrsC_eq] at hx; exact False.elim (List.not_mem_nil hx)
    | cons r' rest' =>
      simp only [samplePoints, List.map_cons, Prod.mk.injEq, List.cons.injEq, and_true]
      apply hconst
      intro x hxC
      left
      have hx_in : x ∈ r₀ :: rest := hrs_eq ▸ hsub x hxC
      have hr0_le : r₀ ≤ x := by
        rcases List.mem_cons.mp hx_in with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hrs.1).1 x hx').le
      have hr'_le : r' ≤ x := by
        rw [hrsC_eq] at hxC hrs_core
        rcases List.mem_cons.mp hxC with rfl | hx'
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hrs_core.1).1 x hx').le
      exact ⟨by linarith, by linarith⟩

/-- Helper: sample points of a root segment `seg` bounded on the left by `a` and right by `b`. -/
def segPointsGo {K : Type*} [Field K] (b prev : K) : List K → List K
  | [] => [(prev + b) / 2]
  | d :: ds => ((prev + d) / 2) :: d :: segPointsGo b d ds

def segPoints {K : Type*} [Field K] (a b : K) : List K → List K
  | [] => [(a + b) / 2]
  | c :: cs => ((a + c) / 2) :: c :: segPointsGo b c cs

private lemma foldr_min_le_init {α : Type*} [LinearOrder α] (l : List α) (init : α) :
    l.foldr min init ≤ init := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans (min_le_right _ _) ih

private lemma init_le_foldr_max {α : Type*} [LinearOrder α] (l : List α) (init : α) :
    init ≤ l.foldr max init := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact le_trans ih (le_max_right _ _)

private lemma foldr_min_le_mem {α : Type*} [LinearOrder α] (l : List α) (init : α) {x : α}
    (hx : x ∈ l) : l.foldr min init ≤ x := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih hx')

private lemma mem_le_foldr_max {α : Type*} [LinearOrder α] (l : List α) (init : α) {x : α}
    (hx : x ∈ l) : x ≤ l.foldr max init := by
  induction l with
  | nil => exact False.elim (List.not_mem_nil hx)
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

/-- **Core Lemma 3 (Sign-Table Extension):**
Given `p ≠ 0`, `L_core = derivative p :: L'`, `IsRootList L_core rs_core`, and the signs
`s_negInf` and `s_posInf` of `p` at `-∞` and `+∞`, `extendTableAux` produces the exact
sign table of `p :: L_core`. -/
lemma realizesTable_extendTableAux (p : K[X]) (hpdeg_pos : 0 < p.natDegree) (L' : List K[X])
    {rs_core : List K} (hrs : IsRootList (derivative p :: L') rs_core) :
    letI : LinearOrder K := realClosedLinearOrder K
    let s_posInf := signOf p.leadingCoeff
    let s_negInf := if Even p.natDegree then s_posInf else s_posInf.flip
    RealizesTable (p :: derivative p :: L')
      (extendTableAux s_negInf (signTable (derivative p :: L') rs_core)
        (rs_core.map (fun r => signOf (p.eval r))) s_posInf) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  have hp : p ≠ 0 := fun h => by simp [h] at hpdeg_pos
  let L_core := derivative p :: L'
  let s_posInf := signOf p.leadingCoeff
  let s_negInf := if Even p.natDegree then s_posInf else s_posInf.flip
  obtain ⟨rs_new, hrs_new⟩ := exists_isRootList (p :: L_core)
  refine ⟨rs_new, hrs_new, ?_⟩
  -- Helper: `L_core` has constant sign on any interval disjoint from `rs_core`
  have hconst_core : ∀ u v : K,
      (∀ r ∈ rs_core, (u < r ∧ v < r) ∨ (r < u ∧ r < v)) →
      L_core.map (fun q => signOf (q.eval u)) = L_core.map (fun q => signOf (q.eval v)) := by
    intro u v hrel
    refine List.map_congr_left fun q hq => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases huv : u = v
      · rw [huv]
      · rcases lt_or_gt_of_ne huv with hlt | hlt
        · apply signOf_eval_eq_of_no_root q hlt
          intro x hux hxv hqx
          have hxC : x ∈ rs_core := (hrs.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxC with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact not_lt_of_ge hxv h2
          · exact not_lt_of_ge hux h1
        · symm
          apply signOf_eval_eq_of_no_root q hlt
          intro x hvx hxu hqx
          have hxC : x ∈ rs_core := (hrs.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxC with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact not_lt_of_ge hxu h1
          · exact not_lt_of_ge hvx h2
  -- Helper: `p :: L_core` has constant sign on any interval disjoint from `rs_new`
  have hconst_new : ∀ u v : K,
      (∀ r ∈ rs_new, (u < r ∧ v < r) ∨ (r < u ∧ r < v)) →
      (p :: L_core).map (fun q => signOf (q.eval u)) =
        (p :: L_core).map (fun q => signOf (q.eval v)) := by
    intro u v hrel
    refine List.map_congr_left fun q hq => ?_
    by_cases hq0 : q = 0
    · simp [hq0]
    · by_cases huv : u = v
      · rw [huv]
      · rcases lt_or_gt_of_ne huv with hlt | hlt
        · apply signOf_eval_eq_of_no_root q hlt
          intro x hux hxv hqx
          have hxN : x ∈ rs_new := (hrs_new.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxN with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact not_lt_of_ge hxv h2
          · exact not_lt_of_ge hux h1
        · symm
          apply signOf_eval_eq_of_no_root q hlt
          intro x hvx hxu hqx
          have hxN : x ∈ rs_new := (hrs_new.2 x).mpr ⟨q, hq, hq0, hqx⟩
          rcases hrel x hxN with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact not_lt_of_ge hxu h1
          · exact not_lt_of_ge hvx h2
  -- Helper: `derivative p` has no root outside `rs_core` (when `derivative p ≠ 0`, and when
  -- `derivative p = 0`, `p` is constant nonzero so `s_negInf = s_posInf`, no opposite signs)
  have hderiv_ne : ∀ x : K, x ∉ rs_core → 0 < p.natDegree → (derivative p).eval x ≠ 0 := by
    intro x hx hdeg hdx
    have hdp0 : derivative p ≠ 0 := by
      intro h0
      have hc := congrArg (fun q => q.coeff (p.natDegree - 1)) h0
      rw [coeff_derivative, coeff_zero, Nat.sub_add_cancel hdeg] at hc
      have hne1 : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
      have hne2 : ((p.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by
        rw [← Nat.cast_add_one, Nat.sub_add_cancel hdeg]
        exact Nat.cast_ne_zero.mpr hdeg.ne'
      exact mul_ne_zero hne1 hne2 hc
    exact hx ((hrs.2 x).mpr ⟨derivative p, List.mem_cons_self, hdp0, hdx⟩)
  -- `0 < p.natDegree`, so `derivative p ≠ 0` and `p` is strictly monotone on every
  -- open interval between consecutive roots of `rs_core`.
  have hinterval_seg : ∀ (a b : K), a < b →
        (∀ x : K, a < x → x < b → x ∉ rs_core) →
        let sL := signOf (p.eval a)
      let sR := signOf (p.eval b)
      let intRow := L_core.map (fun q => signOf (q.eval ((a + b) / 2)))
      (sL.isOpposite sR = true →
        ∃! c : K, a < c ∧ c < b ∧ c ∈ rs_new) ∧
      (∀ c : K, a < c → c < b → c ∈ rs_new →
        sL.isOpposite sR = true ∧
        (p :: L_core).map (fun q => signOf (q.eval ((a + c) / 2))) = sL :: intRow ∧
        (p :: L_core).map (fun q => signOf (q.eval c)) = .zero :: intRow ∧
        (p :: L_core).map (fun q => signOf (q.eval ((c + b) / 2))) = sR :: intRow) ∧
      (sL.isOpposite sR = false →
        (∀ x : K, a < x → x < b → x ∉ rs_new) ∧
        (p :: L_core).map (fun q => signOf (q.eval ((a + b) / 2))) =
          Sign.intervalSign sL sR :: intRow) := by
    intro a b hab hno_core
    have hderiv_ab : ∀ x : K, a < x → x < b → (derivative p).eval x ≠ 0 :=
      fun x hax hxb => hderiv_ne x (hno_core x hax hxb) hpdeg_pos
    have hmem_new_iff : ∀ x : K, a < x → x < b → (x ∈ rs_new ↔ p.eval x = 0) := by
      intro x hax hxb
      rw [hrs_new.2]
      constructor
      · rintro ⟨q, hq, hq0, hqx⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hqx
        · exact False.elim (hno_core x hax hxb ((hrs.2 x).mpr ⟨q, hq', hq0, hqx⟩))
      · intro hpx
        exact ⟨p, List.mem_cons_self, hp, hpx⟩
    have hchar := interval_root_characterization p hab hderiv_ab
    have hcore_same : ∀ x : K, a < x → x < b →
        L_core.map (fun q => signOf (q.eval x)) =
          L_core.map (fun q => signOf (q.eval ((a + b) / 2))) := by
      intro x hax hxb
      apply hconst_core
      intro r hr
      by_cases hra : r ≤ a
      · right; exact ⟨lt_of_le_of_lt hra hax, by linarith⟩
      · left
        have hbr : b ≤ r := by
          by_contra! hlt; exact hno_core r (lt_of_not_ge hra) hlt hr
        exact ⟨lt_of_lt_of_le hxb hbr, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · intro hopp
      obtain ⟨c, ⟨hac, hcb, hc0⟩, huniq⟩ := hchar.mpr hopp
      exact ⟨c, ⟨hac, hcb, (hmem_new_iff c hac hcb).mpr hc0⟩,
        fun c' ⟨hac', hc'b, hc'm⟩ => huniq c' ⟨hac', hc'b, (hmem_new_iff c' hac' hc'b).mp hc'm⟩⟩
    · intro c hac hcb hc_mem
      have hc0 : p.eval c = 0 := (hmem_new_iff c hac hcb).mp hc_mem
      have huniq : ∃! c' : K, a < c' ∧ c' < b ∧ p.eval c' = 0 := by
        refine ⟨c, ⟨hac, hcb, hc0⟩, fun c' ⟨hac', hc'b, hc'0⟩ => ?_⟩
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact eval_ne_of_deriv_ne_zero p hderiv_ab c' c hac'.le hlt hcb.le (hc'0.trans hc0.symm)
        · exact eval_ne_of_deriv_ne_zero p hderiv_ab c c' hac.le hlt hc'b.le (hc0.trans hc'0.symm)
      have hopp : (signOf (p.eval a)).isOpposite (signOf (p.eval b)) = true := hchar.mp huniq
      have hno_left : ∀ x : K, a < x → x < c → p.eval x ≠ 0 := fun x hax hxc hpx =>
        hxc.ne (huniq.unique ⟨hax, lt_trans hxc hcb, hpx⟩ ⟨hac, hcb, hc0⟩)
      have hno_right : ∀ x : K, c < x → x < b → p.eval x ≠ 0 := fun x hcx hxb hpx =>
        hcx.ne' (huniq.unique ⟨lt_trans hac hcx, hxb, hpx⟩ ⟨hac, hcb, hc0⟩)
      have ha_ne : p.eval a ≠ 0 := fun h =>
        eval_ne_of_deriv_ne_zero p hderiv_ab a c le_rfl hac hcb.le (h.trans hc0.symm)
      have hb_ne : p.eval b ≠ 0 := fun h =>
        eval_ne_of_deriv_ne_zero p hderiv_ab c b hac.le hcb le_rfl (hc0.trans h.symm)
      refine ⟨hopp, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, hcore_same ((a + c) / 2) (by linarith) (by linarith)⟩
        symm
        apply signOf_eval_eq_of_no_root p (by linarith : a < (a + c) / 2)
        intro x hax hxm
        rcases eq_or_lt_of_le hax with rfl | hlt
        · exact ha_ne
        · exact hno_left x hlt (by linarith)
      · simp only [List.map_cons, List.cons.injEq]
        exact ⟨signOf_eq_zero.mpr hc0, hcore_same c hac hcb⟩
      · simp only [List.map_cons, List.cons.injEq]
        refine ⟨?_, hcore_same ((c + b) / 2) (by linarith) (by linarith)⟩
        apply signOf_eval_eq_of_no_root p (by linarith : (c + b) / 2 < b)
        intro x hmx hxb
        rcases eq_or_lt_of_le hxb with rfl | hlt
        · exact hb_ne
        · exact hno_right x (by linarith) hlt
    · intro hnot_opp
      have hno_p : ∀ x : K, a < x → x < b → p.eval x ≠ 0 := by
        intro x hax hxb hpx
        have huniq : ∃! c' : K, a < c' ∧ c' < b ∧ p.eval c' = 0 := by
          refine ⟨x, ⟨hax, hxb, hpx⟩, fun c' ⟨hac', hc'b, hc'0⟩ => ?_⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hlt
          · exact eval_ne_of_deriv_ne_zero p hderiv_ab c' x hac'.le hlt hxb.le (hc'0.trans hpx.symm)
          · exact eval_ne_of_deriv_ne_zero p hderiv_ab x c' hax.le hlt hc'b.le (hpx.trans hc'0.symm)
        have := hchar.mp huniq
        rw [this] at hnot_opp
        exact Bool.noConfusion hnot_opp
      refine ⟨fun x hax hxb hxN => hno_p x hax hxb ((hmem_new_iff x hax hxb).mp hxN), ?_⟩
      simp only [List.map_cons, List.cons.injEq, L_core, and_true]
      exact interval_no_root_sign p (by linarith) (by linarith) hderiv_ab hno_p
  -- Choose global bounds `a₀ < min(rs_new)` and `b₀ > max(rs_new)` with `a₀ < b₀`,
  -- `signOf (p.eval a₀) = s_negInf`, and `signOf (p.eval b₀) = s_posInf`.
  obtain ⟨Mneg, hMneg⟩ := eval_sign_at_large_neg p hp
  obtain ⟨Mpos, hMpos⟩ := eval_sign_at_large_pos p hp
  let a₀ : K := min (rs_new.foldr min Mneg) Mpos - 2
  let b₀ : K := max (rs_new.foldr max Mpos) Mneg + 2
  have ha₀_lt_M : a₀ < Mneg := by
    have : min (rs_new.foldr min Mneg) Mpos ≤ Mneg :=
      le_trans (min_le_left _ _) (foldr_min_le_init rs_new Mneg)
    linarith
  have hb₀_gt_M : Mpos < b₀ := by
    have : Mpos ≤ max (rs_new.foldr max Mpos) Mneg :=
      le_trans (init_le_foldr_max rs_new Mpos) (le_max_left _ _)
    linarith
  have ha₀_lt_b₀ : a₀ < b₀ := by
    have h1 : min (rs_new.foldr min Mneg) Mpos ≤ Mpos := min_le_right _ _
    linarith
  have ha₀_lt_new : ∀ r ∈ rs_new, a₀ < r := fun r hr => by
    have : min (rs_new.foldr min Mneg) Mpos ≤ r :=
      le_trans (min_le_left _ _) (foldr_min_le_mem rs_new Mneg hr)
    linarith
  have hb₀_gt_new : ∀ r ∈ rs_new, r < b₀ := fun r hr => by
    have : r ≤ max (rs_new.foldr max Mpos) Mneg :=
      le_trans (mem_le_foldr_max rs_new Mpos hr) (le_max_left _ _)
    linarith
  have hsub_core : ∀ r ∈ rs_core, r ∈ rs_new := fun r hr => by
    obtain ⟨q, hq, hq0, hqr⟩ := (hrs.2 r).mp hr
    exact (hrs_new.2 r).mpr ⟨q, List.mem_cons_of_mem p hq, hq0, hqr⟩
  have ha₀_sign : signOf (p.eval a₀) = s_negInf := hMneg a₀ ha₀_lt_M
  have hb₀_sign : signOf (p.eval b₀) = s_posInf := hMpos b₀ hb₀_gt_M
  -- Define the exact segment of `signTable (p :: L_core) rs_new` on `(a, b)` for any `a < b`:
  -- Given a sublist `l` of `rs_core` inside `(a, b)` containing all `rs_core`-roots in `(a, b)`,
  -- `extendTableAux (signOf (p.eval a)) ((t0 :: samplePointsAux l).map f_core) (l.map (signOf ∘ p.eval)) (signOf (p.eval b))`
  -- equals the exact sign-vector list of `(p :: L_core)` on the sample points of `rs_new.filter (a < · ∧ · < b)`!
  let f_core : K → List Sign := fun t => L_core.map (fun q => signOf (q.eval t))
  let f_new : K → List Sign := fun t => (p :: L_core).map (fun q => signOf (q.eval t))
  -- Helper: the single-interval case (`l = []`, i.e., no `rs_core`-root in `(a, b)`)
  have hbase_seg : ∀ (a b t0 : K), a < b → a < t0 → t0 < b →
      (∀ x : K, a < x → x < b → x ∉ rs_core) →
      insertIntervalCol (signOf (p.eval a)) (f_core t0) (signOf (p.eval b)) =
        match rs_new.filter (fun x => decide (a < x ∧ x < b)) with
        | [] => [f_new ((a + b) / 2)]
        | [c] => [f_new ((a + c) / 2), f_new c, f_new ((c + b) / 2)]
        | _ => [] := by
    intro a b t0 hab hat0 ht0b hno
    have hseg := hinterval_seg a b hab hno
    have hft0 : f_core t0 = f_core ((a + b) / 2) := by
      apply hconst_core
      intro r hr
      by_cases hra : r ≤ a
      · right; exact ⟨lt_of_le_of_lt hra hat0, by linarith⟩
      · left
        have hbr : b ≤ r := by by_contra! hlt; exact hno r (lt_of_not_ge hra) hlt hr
        exact ⟨lt_of_lt_of_le ht0b hbr, by linarith⟩
    rw [hft0]
    cases hopp : (signOf (p.eval a)).isOpposite (signOf (p.eval b)) with
    | true =>
      obtain ⟨c, ⟨hac, hcb, hcN⟩, huniq⟩ := hseg.1 hopp
      have hfilt : rs_new.filter (fun x => decide (a < x ∧ x < b)) = [c] := by
        apply eq_of_pairwise_lt_of_mem_iff (hrs_new.1.filter _) (List.pairwise_singleton _ _)
        intro x
        simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
        exact ⟨fun ⟨hxN, hax, hxb⟩ => huniq x ⟨hax, hxb, hxN⟩,
          fun hxc => hxc ▸ ⟨hcN, hac, hcb⟩⟩
      rw [hfilt]
      obtain ⟨_, h1, h2, h3⟩ := hseg.2.1 c hac hcb hcN
      simp only [insertIntervalCol, hopp, ↓reduceIte, f_new, f_core]
      rw [h1, h2, h3]
    | false =>
      obtain ⟨hnoN, hrow⟩ := hseg.2.2 hopp
      have hfilt : rs_new.filter (fun x => decide (a < x ∧ x < b)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hxN
        simp only [decide_eq_true_eq, not_and]
        intro hax hxb
        exact hnoN x hax hxb hxN
      rw [hfilt]
      simp only [insertIntervalCol, hopp, Bool.false_eq_true, ↓reduceIte, f_new, f_core]
      rw [hrow]
  -- Helper: splitting `segPoints a b (rs_new ∩ (a, b))` at an interior root `r ∈ rs_new ∩ (a, b)`
  have hseg_split : ∀ (a r b : K), a < r → r < b → r ∈ rs_new →
      (segPoints a b (rs_new.filter (fun x => decide (a < x ∧ x < b)))).map f_new =
        (segPoints a r (rs_new.filter (fun x => decide (a < x ∧ x < r)))).map f_new ++
        f_new r :: (segPoints r b (rs_new.filter (fun x => decide (r < x ∧ x < b)))).map f_new := by
    intro a r b har hrb hrN
    set sL := rs_new.filter (fun x => decide (a < x ∧ x < r))
    set sR := rs_new.filter (fun x => decide (r < x ∧ x < b))
    have hcomb : rs_new.filter (fun x => decide (a < x ∧ x < b)) = sL ++ r :: sR := by
      have hpw_R : (sL ++ r :: sR).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hrs_new.1.filter _, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun y hy => ?_, hrs_new.1.filter _⟩
          exact (List.mem_filter.mp hy |> fun h => (decide_eq_true_eq.mp h.2).1)
        · intro x hx y hy
          have hxr : x < r := (decide_eq_true_eq.mp (List.mem_filter.mp hx).2).2
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hxr
          · exact lt_trans hxr (decide_eq_true_eq.mp (List.mem_filter.mp hy').2).1
      apply eq_of_pairwise_lt_of_mem_iff (hrs_new.1.filter _) hpw_R
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, List.mem_append, List.mem_cons, sL, sR]
      constructor
      · rintro ⟨hxN, hax, hxb⟩
        rcases lt_trichotomy x r with hlt | rfl | hgt
        · exact Or.inl ⟨hxN, hax, hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxN, hgt, hxb⟩)
      · rintro (⟨hxN, hax, hxr⟩ | rfl | ⟨hxN, hrx, hxb⟩)
        · exact ⟨hxN, hax, lt_trans hxr hrb⟩
        · exact ⟨hrN, har, hrb⟩
        · exact ⟨hxN, lt_trans har hrx, hxb⟩
    rw [hcomb]
    have hgo_app : ∀ (prev : K) (l₁ l₂ : List K),
        segPointsGo b prev (l₁ ++ r :: l₂) =
          segPointsGo r prev l₁ ++ r :: segPointsGo b r l₂ := by
      intro prev l₁
      induction l₁ generalizing prev with
      | nil => intro l₂; simp [segPointsGo]
      | cons d ds ih =>
        intro l₂
        rw [List.cons_append, segPointsGo, segPointsGo, List.cons_append, List.cons_append, ih d]
    cases sL with
    | nil =>
      cases sR with
      | nil => simp [segPoints, segPointsGo]
      | cons d ds => simp [segPoints, segPointsGo]
    | cons c cs =>
      cases sR with
      | nil => simp [segPoints, segPointsGo, hgo_app]
      | cons d ds => simp [segPoints, segPointsGo, hgo_app]
  -- Helper: `insertIntervalCol` matches `segPoints` on any interval `(a, b)` with no `rs_core`-root
  have hbase_segPoints : ∀ (a b t0 : K), a < b → a < t0 → t0 < b →
      (∀ x : K, a < x → x < b → x ∉ rs_core) →
      insertIntervalCol (signOf (p.eval a)) (f_core t0) (signOf (p.eval b)) =
        (segPoints a b (rs_new.filter (fun x => decide (a < x ∧ x < b)))).map f_new := by
    intro a b t0 hab hat0 ht0b hno
    rw [hbase_seg a b t0 hab hat0 ht0b hno]
    cases hfilt : rs_new.filter (fun x => decide (a < x ∧ x < b)) with
    | nil => simp [segPoints]
    | cons c cs =>
      cases cs with
      | nil => simp [segPoints, segPointsGo]
      | cons d ds =>
        exfalso
        have hseg := hinterval_seg a b hab hno
        have hc_in : c ∈ rs_new ∧ a < c ∧ c < b := by
          have : c ∈ rs_new.filter (fun x => decide (a < x ∧ x < b)) := by rw [hfilt]; exact List.mem_cons_self
          simpa [List.mem_filter] using this
        have hd_in : d ∈ rs_new ∧ a < d ∧ d < b := by
          have : d ∈ rs_new.filter (fun x => decide (a < x ∧ x < b)) := by
            rw [hfilt]; exact List.mem_cons_of_mem c List.mem_cons_self
          simpa [List.mem_filter] using this
        have hcd : c < d := by
          have hpw' : (c :: d :: ds).Pairwise (· < ·) := by rw [← hfilt]; exact hrs_new.1.filter _
          exact (List.pairwise_cons.mp hpw').1 d List.mem_cons_self
        have hopp := (hseg.2.1 c hc_in.2.1 hc_in.2.2 hc_in.1).1
        obtain ⟨_, _, huniq⟩ := hseg.1 hopp
        exact hcd.ne ((huniq c ⟨hc_in.2.1, hc_in.2.2, hc_in.1⟩).trans
          (huniq d ⟨hd_in.2.1, hd_in.2.2, hd_in.1⟩).symm)
  -- Main induction on `l` (suffix of `rs_core` inside `(a, b₀)`)
  have hmain : ∀ (l : List K) (a t0 : K),
      a < b₀ → a < t0 → t0 < b₀ →
      l.Pairwise (· < ·) →
      (∀ x ∈ l, t0 < x ∧ x < b₀) →
      (∀ x : K, a < x → x < b₀ → (x ∈ rs_core ↔ x ∈ l)) →
      extendTableAux (signOf (p.eval a))
        ((t0 :: samplePointsAux l).map f_core)
        (l.map (fun r => signOf (p.eval r)))
        (signOf (p.eval b₀)) =
      (segPoints a b₀ (rs_new.filter (fun x => decide (a < x ∧ x < b₀)))).map f_new := by
    intro l
    induction l with
    | nil =>
      intro a t0 hab hat0 ht0b _ _ hcov
      simp only [samplePointsAux, List.map_cons, List.map_nil, extendTableAux]
      exact hbase_segPoints a b₀ t0 hab hat0 ht0b
        (fun x hax hxb hxC => List.not_mem_nil ((hcov x hax hxb).mp hxC))
    | cons r tl ih =>
      intro a t0 hab hat0 ht0b hpw hmem hcov
      have hr_in : t0 < r ∧ r < b₀ := hmem r List.mem_cons_self
      have har : a < r := lt_trans hat0 hr_in.1
      have hrb : r < b₀ := hr_in.2
      have hrC : r ∈ rs_core := (hcov r har hrb).mpr List.mem_cons_self
      have hrN : r ∈ rs_new := hsub_core r hrC
      have hno_ar : ∀ x : K, a < x → x < r → x ∉ rs_core := by
        intro x hax hxr hxC
        have hx_in : x ∈ r :: tl := (hcov x hax (lt_trans hxr hrb)).mp hxC
        rcases List.mem_cons.mp hx_in with rfl | hxtl
        · exact lt_irrefl x hxr
        · exact not_lt_of_gt ((List.pairwise_cons.mp hpw).1 x hxtl) hxr
      have hleft_seg := hbase_segPoints a r t0 har hat0 hr_in.1 hno_ar
      rw [hseg_split a r b₀ har hrb hrN]
      cases tl with
      | nil =>
        simp only [samplePointsAux, List.map_cons, List.map_nil, extendTableAux]
        rw [hleft_seg]
        congr 1; congr 1
        have hno_rb : ∀ x : K, r < x → x < b₀ → x ∉ rs_core := by
          intro x hrx hxb hxC
          have hx_in : x ∈ [r] := (hcov x (lt_trans har hrx) hxb).mp hxC
          exact hrx.ne' (List.mem_singleton.mp hx_in)
        have hr1_lt_b₀ : r + 1 < b₀ := by
          have hle : r ≤ max (rs_new.foldr max Mpos) Mneg := by
            have hle' : ∀ (m : List K) (x : K), x ∈ m → x ≤ m.foldr max Mpos := by
              intro m; induction m with
              | nil => intro x hx; exact False.elim (List.not_mem_nil hx)
              | cons y ys ihy =>
                intro x hx; rcases List.mem_cons.mp hx with rfl | hx'
                · exact le_max_left _ _
                · exact le_trans (ihy x hx') (le_max_right _ _)
            exact le_trans (hle' rs_new r hrN) (le_max_left _ _)
          linarith
        exact hbase_segPoints r b₀ (r + 1) hrb (by linarith) hr1_lt_b₀ hno_rb
      | cons r₂ tl' =>
        have hstep_sp : samplePointsAux (r :: r₂ :: tl') =
            r :: ((r + r₂) / 2) :: samplePointsAux (r₂ :: tl') := rfl
        rw [hstep_sp, List.map_cons, List.map_cons, List.map_cons, List.map_cons, extendTableAux]
        rw [hleft_seg]
        congr 1; congr 1
        have hrr2 : r < r₂ := (List.pairwise_cons.mp hpw).1 r₂ List.mem_cons_self
        have hr2b : r₂ < b₀ := (hmem r₂ (List.mem_cons_of_mem r List.mem_cons_self)).2
        have hih := ih r ((r + r₂) / 2) hrb (by linarith) (by linarith)
          (List.pairwise_cons.mp hpw).2
          (fun x hx => by
            have hxb := (hmem x (List.mem_cons_of_mem r hx)).2
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ⟨by linarith, hxb⟩
            · have := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw).2).1 x hx'
              exact ⟨by linarith, hxb⟩)
          (fun x hrx hxb => by
            rw [hcov x (lt_trans har hrx) hxb, List.mem_cons]
            exact ⟨fun h => h.resolve_left hrx.ne', fun h => Or.inr h⟩)
        rw [List.map_cons] at hih
        exact hih
  -- Relate `(segPoints a₀ b₀ rs_new).map f_new` to `signTable (p :: L_core) rs_new`
  have hfilt_all : rs_new.filter (fun x => decide (a₀ < x ∧ x < b₀)) = rs_new := by
    rw [List.filter_eq_self]
    intro x hx
    exact decide_eq_true ⟨ha₀_lt_new x hx, hb₀_gt_new x hx⟩
  have hseg_eq_table : (segPoints a₀ b₀ rs_new).map f_new = signTable (p :: L_core) rs_new := by
    cases hrsN_eq : rs_new with
    | nil =>
      simp only [segPoints, signTable, samplePoints, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      apply hconst_new
      intro x hx; rw [hrsN_eq] at hx; exact False.elim (List.not_mem_nil hx)
    | cons c cs =>
      simp only [segPoints, signTable, samplePoints, List.map_cons, List.cons.injEq, true_and]
      refine ⟨?_, ?_⟩
      · apply hconst_new
        intro x hx
        left
        rw [hrsN_eq] at hx hrs_new
        have hcx : c ≤ x := by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hrs_new.1).1 x hx').le
        have ha₀c : a₀ < c := ha₀_lt_new c (hrsN_eq ▸ List.mem_cons_self)
        exact ⟨by linarith, by linarith⟩
      · -- `segPointsGo b₀ c cs` agrees with `samplePointsAux (c :: cs)` after `c`!
        have hgo_sp : ∀ (prev : K) (ds : List K),
            (prev :: ds).Pairwise (· < ·) →
            (∀ x ∈ prev :: ds, x ∈ rs_new) →
            (∀ r ∈ rs_new, prev < r → r ∈ ds) →
            (segPointsGo b₀ prev ds).map f_new =
              (samplePointsAux (prev :: ds)).tail.map f_new := by
          intro prev ds
          induction ds generalizing prev with
          | nil =>
            intro _ hmem hcov
            simp only [segPointsGo, samplePointsAux, List.tail_cons, List.map_cons, List.map_nil,
              List.cons.injEq, and_true]
            apply hconst_new
            intro x hx
            right
            have hxp : x ≤ prev := by
              by_contra! hgt
              exact List.not_mem_nil (hcov x hx hgt)
            have hpb : prev < b₀ := hb₀_gt_new prev (hmem prev List.mem_cons_self)
            exact ⟨by linarith, by linarith⟩
          | cons d ds' ih =>
            intro hpw_d hmem hcov
            have hsp : samplePointsAux (prev :: d :: ds') =
                prev :: ((prev + d) / 2) :: samplePointsAux (d :: ds') := rfl
            rw [hsp]
            simp only [segPointsGo, List.tail_cons, List.map_cons, List.cons.injEq, true_and]
            have hih := ih d (List.pairwise_cons.mp hpw_d).2
              (fun x hx => hmem x (List.mem_cons_of_mem prev hx))
              (fun r hr hdr => by
                have hpd : prev < d := (List.pairwise_cons.mp hpw_d).1 d List.mem_cons_self
                have hr_in := hcov r hr (lt_trans hpd hdr)
                rcases List.mem_cons.mp hr_in with rfl | h'
                · exact False.elim (lt_irrefl r hdr)
                · exact h')
            cases ds' with
            | nil =>
              simp only [samplePointsAux, List.tail_cons, List.map_cons, List.map_nil] at hih ⊢
              exact congrArg (List.cons _) hih
            | cons e es =>
              have hsp2 : samplePointsAux (d :: e :: es) =
                  d :: ((d + e) / 2) :: samplePointsAux (e :: es) := rfl
              rw [hsp2, List.tail_cons] at hih
              rw [hsp2, List.map_cons]
              exact congrArg (List.cons _) hih
        have hres := hgo_sp c cs (hrsN_eq ▸ hrs_new.1)
          (fun x hx => hrsN_eq ▸ hx)
          (fun r hr hcr => by
            rw [hrsN_eq] at hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact False.elim (lt_irrefl r hcr)
            · exact hr')
        cases cs with
        | nil =>
          simp only [samplePointsAux, List.tail_cons, List.map_cons, List.map_nil] at hres ⊢
          exact congrArg (List.cons _) hres
        | cons d ds =>
          have hsp : samplePointsAux (c :: d :: ds) =
              c :: ((c + d) / 2) :: samplePointsAux (d :: ds) := rfl
          rw [hsp, List.tail_cons] at hres
          rw [hsp, List.map_cons]
          exact congrArg (List.cons _) hres
  -- Finally apply `hmain` to `rs_core`!
  have ha₀_sign' : signOf (p.eval a₀) =
      if Even p.natDegree then signOf p.leadingCoeff else (signOf p.leadingCoeff).flip := ha₀_sign
  have hb₀_sign' : signOf (p.eval b₀) = signOf p.leadingCoeff := hb₀_sign
  change extendTableAux _ (signTable L_core rs_core) _ _ = _
  rw [← hseg_eq_table, ← hfilt_all, ← ha₀_sign', ← hb₀_sign']
  cases hrsC_eq : rs_core with
  | nil =>
    rw [hrsC_eq] at hrs
    simp only [signTable, samplePoints, List.map_cons, List.map_nil, extendTableAux]
    have h0_eq : f_core 0 = f_core ((a₀ + b₀) / 2) := by
      apply hconst_core
      intro x hx; rw [hrsC_eq] at hx; exact False.elim (List.not_mem_nil hx)
    change insertIntervalCol (signOf (p.eval a₀)) (f_core 0) (signOf (p.eval b₀)) = _
    rw [h0_eq]
    exact hbase_segPoints a₀ b₀ ((a₀ + b₀) / 2) ha₀_lt_b₀ (by linarith) (by linarith)
      (fun x _ _ hx => List.not_mem_nil (hrsC_eq ▸ hx))
  | cons r₀ rest =>
    have hr₀_in : r₀ ∈ rs_new := hsub_core r₀ (hrsC_eq ▸ List.mem_cons_self)
    have ha₀_lt_r₀1 : a₀ < r₀ - 1 := by
      have : min (rs_new.foldr min Mneg) Mpos ≤ r₀ :=
        le_trans (min_le_left _ _) (foldr_min_le_mem rs_new Mneg hr₀_in)
      linarith
    have hr₀1_lt_b₀ : r₀ - 1 < b₀ := by linarith [hb₀_gt_new r₀ hr₀_in]
    exact hmain (r₀ :: rest) a₀ (r₀ - 1) ha₀_lt_b₀ ha₀_lt_r₀1 hr₀1_lt_b₀
      (hrsC_eq ▸ hrs.1)
      (fun x hx => by
        have hxN : x ∈ rs_new := hsub_core x (hrsC_eq ▸ hx)
        have hxb := hb₀_gt_new x hxN
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨by linarith, hxb⟩
        · have := (List.pairwise_cons.mp (hrsC_eq ▸ hrs.1)).1 x hx'
          exact ⟨by linarith, hxb⟩)
      (fun x _ _ => by rw [hrsC_eq])

end CoreAndExtend

end
end CRNT.RatioClosure.RealClosed
