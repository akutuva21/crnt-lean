import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Order.Zorn

/-!
# Artin–Schreier Real Closure and Canonical Order on Real Closed Fields

1. Every formally real field `B` embeds into an algebraic extension `K` that is real closed
   (`IsRealClosed K`), constructed via Zorn's lemma inside `AlgebraicClosure B`.
2. Every real closed field `K` carries a unique compatible linear order (`x ≤ y ↔ IsSquare (y - x)`),
   making `K` a strictly ordered field (`LinearOrder K`, `IsStrictOrderedRing K`).
3. Every `ℝ`-algebra homomorphism `ℝ →+* K` into a real closed field is strictly order-preserving.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial IntermediateField

noncomputable section

/-! ## Helpers for `IsFormallyReal` and `IsSumSq` -/

lemma isSumSq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {s : R}
    (hs : IsSumSq s) : IsSumSq (f s) := by
  induction hs with
  | zero => rw [map_zero]; exact .zero
  | sq_add a _ ih => rw [map_add, map_mul]; exact .sq_add _ ih

lemma isFormallyReal_of_injective {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (f : R →+* S) (hf : Function.Injective f) [IsFormallyReal S] : IsFormallyReal R := by
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs he
  apply hf
  rw [map_zero]
  have h1 : f a * f a + f s = 0 := by
    rw [← map_mul, ← map_add, he, map_zero]
  exact mul_self_eq_zero.mp
    (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self (f a)) (isSumSq_map f hs) h1)

lemma isSumSq_neg_one_of_not_isFormallyReal {F : Type*} [Field F]
    (h : ¬ IsFormallyReal F) : IsSumSq (-1 : F) := by
  by_contra hns
  apply h
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs he
  by_contra ha
  apply hns
  have h1 : -1 = s * (a⁻¹ * a⁻¹) := by
    field_simp [ha]
    linear_combination -he
  rw [h1]
  exact hs.mul (IsSumSq.mul_self a⁻¹)

lemma isFormallyReal_of_isSemireal_field {F : Type*} [Field F] [IsSemireal F] :
    IsFormallyReal F := by
  by_contra h
  exact IsSemireal.not_isSumSq_neg_one F (isSumSq_neg_one_of_not_isFormallyReal h)

lemma isSemireal_of_isFormallyReal {F : Type*} [Field F] [IsFormallyReal F] :
    IsSemireal F := by
  refine ⟨fun {s} hs h1s => ?_⟩
  have h1 : (1 : F) * 1 + s = 0 := by simpa using h1s
  exact one_ne_zero (mul_self_eq_zero.mp
    (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1) hs h1))

lemma isSumSq_iff_exists_fin {R : Type*} [CommRing R] {s : R} :
    IsSumSq s ↔ ∃ (n : ℕ) (f : Fin n → R), s = ∑ i, f i * f i := by
  constructor
  · intro hs
    induction hs with
    | zero => exact ⟨0, Fin.elim0, by simp⟩
    | @sq_add a t _ ih =>
      obtain ⟨n, f, rfl⟩ := ih
      refine ⟨n + 1, Fin.cons a f, ?_⟩
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp [Fin.cons_succ]
  · rintro ⟨n, f, rfl⟩
    induction n with
    | zero => simp [IsSumSq.zero]
    | succ n ih =>
      rw [Fin.sum_univ_succ]
      exact IsSumSq.sq_add (f 0) (ih (fun i => f i.succ))

/-! ## Unique Linear Order on any `IsRealClosed` Field -/

section Order

variable {K : Type*} [Field K] [IsRealClosed K]

lemma isFormallyReal_of_isRealClosed : IsFormallyReal K :=
  isFormallyReal_of_isSemireal_field

lemma isSquare_add {a b : K} (ha : IsSquare a) (hb : IsSquare b) : IsSquare (a + b) := by
  rcases IsRealClosed.isSquare_or_isSquare_neg (a + b) with h | h
  · exact h
  · rcases ha with ⟨u, rfl⟩
    rcases hb with ⟨v, rfl⟩
    rcases h with ⟨w, hw⟩
    have hsum : u * u + (v * v + w * w) = 0 := by linear_combination -hw
    haveI : IsFormallyReal K := isFormallyReal_of_isRealClosed
    have hu : u * u = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self u)
        (IsSumSq.sq_add v (IsSumSq.mul_self w)) hsum
    have hv : v * v = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self v)
        (IsSumSq.mul_self w) (by linear_combination hsum - hu)
    rw [hu, hv, add_zero]
    exact ⟨0, by simp⟩

/-- The canonical linear order on a real closed field: `x ≤ y ↔ IsSquare (y - x)`. -/
def realClosedLinearOrder (K : Type*) [Field K] [IsRealClosed K] : LinearOrder K :=
  haveI : IsFormallyReal K := isFormallyReal_of_isRealClosed
  { le := fun x y => IsSquare (y - x)
    le_refl := fun x => ⟨0, by simp⟩
    le_trans := fun x y z hxy hyz => by
      have h : z - x = (z - y) + (y - x) := by ring
      show IsSquare (z - x)
      rw [h]
      exact isSquare_add hyz hxy
    le_antisymm := fun x y ⟨u, hu⟩ ⟨v, hv⟩ => by
      have hsum : u * u + v * v = 0 := by linear_combination -hu - hv
      have hu0 : u * u = 0 :=
        IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self u) (IsSumSq.mul_self v) hsum
      exact (sub_eq_zero.mp (hu.trans hu0)).symm
    le_total := fun x y => by
      rcases IsRealClosed.isSquare_or_isSquare_neg (y - x) with h | h
      · exact Or.inl h
      · exact Or.inr (by simpa [neg_sub] using h)
    toDecidableLE := Classical.decRel _ }

lemma realClosed_isStrictOrderedRing (K : Type*) [Field K] [IsRealClosed K] :
    @IsStrictOrderedRing K _ (realClosedLinearOrder K).toPartialOrder := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsFormallyReal K := isFormallyReal_of_isRealClosed
  have hle_iff : ∀ x y : K, x ≤ y ↔ IsSquare (y - x) := fun _ _ => Iff.rfl
  have hlt_iff : ∀ x y : K, x < y ↔ IsSquare (y - x) ∧ x ≠ y := fun x y => by
    rw [lt_iff_le_and_ne, hle_iff]
  have hadd : ∀ a b : K, a ≤ b → ∀ c : K, c + a ≤ c + b := by
    intro a b hab c
    rw [hle_iff] at hab ⊢
    simpa [add_sub_add_left_eq_sub] using hab
  have hadd_cancel : ∀ a b c : K, c + a ≤ c + b → a ≤ b := by
    intro a b c h
    rw [hle_iff] at h ⊢
    simpa [add_sub_add_left_eq_sub] using h
  have hpos_mul : ∀ a b : K, 0 < a → 0 < b → 0 < a * b := by
    intro a b ha hb
    rw [hlt_iff] at ha hb ⊢
    rcases ha with ⟨⟨u, hu⟩, hane⟩
    rcases hb with ⟨⟨v, hv⟩, hbne⟩
    refine ⟨⟨u * v, ?_⟩, ?_⟩
    · rw [sub_zero] at hu hv ⊢; rw [hu, hv]; ring
    · exact (mul_ne_zero hane.symm hbne.symm).symm
  exact
    { add_le_add_left := fun a b hab c => by
        rw [add_comm a c, add_comm b c]
        exact hadd a b hab c
      le_of_add_le_add_left := fun a b c h => hadd_cancel b c a h
      zero_le_one := by rw [hle_iff, sub_zero]; exact ⟨1, by simp⟩
      exists_pair_ne := ⟨0, 1, zero_ne_one⟩
      mul_lt_mul_of_pos_left := fun a ha b c hbc => by
        have hpos : 0 < a * (c - b) := hpos_mul a (c - b) ha (by
          rw [hlt_iff] at hbc ⊢; simpa [sub_zero] using ⟨hbc.1, fun h => hbc.2 (sub_eq_zero.mp h.symm).symm⟩)
        rw [hlt_iff] at hpos ⊢
        refine ⟨by simpa [mul_sub, sub_zero] using hpos.1, fun h => hpos.2 ?_⟩
        rw [mul_sub, h, sub_self]
      mul_lt_mul_of_pos_right := fun a ha b c hbc => by
        have hpos : 0 < (c - b) * a := hpos_mul (c - b) a (by
          rw [hlt_iff] at hbc ⊢; simpa [sub_zero] using ⟨hbc.1, fun h => hbc.2 (sub_eq_zero.mp h.symm).symm⟩) ha
        rw [hlt_iff] at hpos ⊢
        refine ⟨by simpa [sub_mul, sub_zero] using hpos.1, fun h => hpos.2 ?_⟩
        rw [sub_mul, h, sub_self] }

/-- Every `ℝ`-algebra map into a real closed field (with its canonical order) is strictly monotone. -/
lemma algebraMap_strictMono (K : Type*) [Field K] [IsRealClosed K] [Algebra ℝ K] :
    @StrictMono ℝ K _ (realClosedLinearOrder K).toPreorder (algebraMap ℝ K) := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro a b hab
  have hsub : 0 < b - a := sub_pos.mpr hab
  have hsq : IsSquare (b - a) := ⟨Real.sqrt (b - a), (Real.mul_self_sqrt hsub.le).symm⟩
  have hsqK : IsSquare (algebraMap ℝ K b - algebraMap ℝ K a) := by
    rcases hsq with ⟨r, hr⟩
    refine ⟨algebraMap ℝ K r, ?_⟩
    rw [← map_sub, hr, map_mul]
  have hne : algebraMap ℝ K a ≠ algebraMap ℝ K b :=
    fun h => hab.ne ((algebraMap ℝ K).injective h)
  exact lt_of_le_of_ne hsqK hne

end Order

/-! ## Artin–Schreier Construction of a Real Closure inside `AlgebraicClosure B` -/

section Existence

variable (B : Type) [Field B] [IsFormallyReal B]

private def chainUnion (C : Set (IntermediateField B (AlgebraicClosure B)))
    (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) : IntermediateField B (AlgebraicClosure B) where
  carrier := ⋃ E ∈ C, (E : Set (AlgebraicClosure B))
  mul_mem' := by
    rintro x y hx hy
    obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
    rcases hC.total hE₁ hE₂ with hle | hle
    · exact Set.mem_iUnion₂.mpr ⟨E₂, hE₂, E₂.mul_mem (hle hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, E₁.mul_mem hx₁ (hle hy₂)⟩
  add_mem' := by
    rintro x y hx hy
    obtain ⟨E₁, hE₁, hx₁⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨E₂, hE₂, hy₂⟩ := Set.mem_iUnion₂.mp hy
    rcases hC.total hE₁ hE₂ with hle | hle
    · exact Set.mem_iUnion₂.mpr ⟨E₂, hE₂, E₂.add_mem (hle hx₁) hy₂⟩
    · exact Set.mem_iUnion₂.mpr ⟨E₁, hE₁, E₁.add_mem hx₁ (hle hy₂)⟩
  inv_mem' := by
    rintro x hx
    obtain ⟨E, hE, hxE⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨E, hE, E.inv_mem hxE⟩
  algebraMap_mem' := fun b => by
    obtain ⟨E, hE⟩ := hne
    exact Set.mem_iUnion₂.mpr ⟨E, hE, E.algebraMap_mem b⟩

private lemma isFormallyReal_chainUnion (C : Set (IntermediateField B (AlgebraicClosure B)))
    (hC : IsChain (· ≤ ·) C) (hne : C.Nonempty) (hfr : ∀ E ∈ C, IsFormallyReal E) :
    IsFormallyReal (chainUnion B C hC hne) := by
  apply IsFormallyReal.of_eq_zero_of_eq_zero_of_mul_self_add
  intro s a hs he
  obtain ⟨n, f, hf⟩ := isSumSq_iff_exists_fin.mp hs
  have hmem : ∀ (k : ℕ) (g : Fin k → chainUnion B C hC hne),
      ∃ E ∈ C, ∀ i, (g i : AlgebraicClosure B) ∈ E := by
    intro k
    induction k with
    | zero =>
      intro _
      obtain ⟨E, hE⟩ := hne
      exact ⟨E, hE, fun i => i.elim0⟩
    | succ k ih =>
      intro g
      obtain ⟨E₁, hE₁, h1⟩ := ih (fun i => g i.succ)
      obtain ⟨E₂, hE₂, h2⟩ := Set.mem_iUnion₂.mp (g 0).2
      rcases hC.total hE₁ hE₂ with hle | hle
      · refine ⟨E₂, hE₂, fun i => ?_⟩
        refine Fin.cases h2 (fun j => hle (h1 j)) i
      · refine ⟨E₁, hE₁, fun i => ?_⟩
        refine Fin.cases (hle h2) h1 i
  obtain ⟨E, hE, hAll⟩ := hmem (n + 1) (Fin.cons a f)
  have : IsFormallyReal E := hfr E hE
  let aE : E := ⟨a.1, hAll 0⟩
  let fE : Fin n → E := fun i => ⟨(f i).1, hAll i.succ⟩
  have heE : aE * aE + ∑ i, fE i * fE i = 0 := by
    apply Subtype.ext
    have hval := congrArg Subtype.val he
    rw [hf] at hval
    simpa [aE, fE] using hval
  have hsE : IsSumSq (∑ i, fE i * fE i) := isSumSq_iff_exists_fin.mpr ⟨n, fE, rfl⟩
  have haE0 : aE = 0 :=
    mul_self_eq_zero.mp (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self aE) hsE heE)
  exact Subtype.ext (show (a : AlgebraicClosure B) = 0 from congrArg Subtype.val haE0)

private lemma exists_maximal_formallyReal :
    ∃ K : IntermediateField B (AlgebraicClosure B),
      IsFormallyReal K ∧ ∀ L : IntermediateField B (AlgebraicClosure B),
        K ≤ L → IsFormallyReal L → L = K := by
  let S : Set (IntermediateField B (AlgebraicClosure B)) := { E | IsFormallyReal E }
  have hbot : (⊥ : IntermediateField B (AlgebraicClosure B)) ∈ S :=
    isFormallyReal_of_injective (IntermediateField.botEquiv B (AlgebraicClosure B)).toRingHom
      (IntermediateField.botEquiv B (AlgebraicClosure B)).injective
  have hchain : ∀ C ⊆ S, IsChain (· ≤ ·) C → ∃ ub ∈ S, ∀ E ∈ C, E ≤ ub := by
    intro C hCS hC
    by_cases hne : C.Nonempty
    · exact ⟨chainUnion B C hC hne,
        isFormallyReal_chainUnion B C hC hne (fun E hE => hCS hE),
        fun E hE x hx => Set.mem_iUnion₂.mpr ⟨E, hE, hx⟩⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨⊥, hbot, fun E hE => False.elim hE⟩
  obtain ⟨K, hK, hmax⟩ := zorn_le₀ S hchain
  exact ⟨K, hK, fun L hKL hL => le_antisymm (hmax hL hKL) hKL⟩

/-- Elements of a quadratic extension `K(r)` with `r² = x ∈ K` have the form `a + b * r`. -/
private lemma mem_adjoin_sqrt {K : IntermediateField B (AlgebraicClosure B)}
    {x : K} {r : AlgebraicClosure B} (hr : r * r = x)
    (z : IntermediateField.adjoin B ((K : Set (AlgebraicClosure B)) ∪ {r})) :
    ∃ a b : K, (z : AlgebraicClosure B) = (a : AlgebraicClosure B) + (b : AlgebraicClosure B) * r := by
  let L : Subfield (AlgebraicClosure B) :=
    { carrier := { w | ∃ a b : K, w = (a : AlgebraicClosure B) + (b : AlgebraicClosure B) * r }
      mul_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ * a₂ + b₁ * b₂ * x, a₁ * b₂ + b₁ * a₂, ?_⟩
        change (K.val a₁ + K.val b₁ * r) * (K.val a₂ + K.val b₂ * r) =
          K.val (a₁ * a₂ + b₁ * b₂ * x) + K.val (a₁ * b₂ + b₁ * a₂) * r
        simp only [map_add, map_mul]
        have hr' : r * r = K.val x := hr
        linear_combination K.val b₁ * K.val b₂ * hr'
      one_mem' := ⟨1, 0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
        refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
        change (K.val a₁ + K.val b₁ * r) + (K.val a₂ + K.val b₂ * r) =
          K.val (a₁ + a₂) + K.val (b₁ + b₂) * r
        simp only [map_add]
        ring
      zero_mem' := ⟨0, 0, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, b, rfl⟩
        refine ⟨-a, -b, ?_⟩
        change -(K.val a + K.val b * r) = K.val (-a) + K.val (-b) * r
        simp only [map_neg]
        ring
      inv_mem' := by
        rintro w ⟨a, b, rfl⟩
        by_cases hb : b = 0
        · refine ⟨a⁻¹, 0, ?_⟩
          simp [hb]
        · by_cases hd : a * a - b * b * x = 0
          · -- Then `r = ± a / b ∈ K`, so `a + b * r ∈ K`
            have hrb : K.val a + K.val b * r = 0 ∨ K.val a - K.val b * r = 0 := by
              apply mul_eq_zero.mp
              have hd' : K.val a * K.val a - K.val b * K.val b * K.val x = 0 := by
                have := congrArg K.val hd
                simpa only [map_sub, map_mul, map_zero] using this
              have hr' : r * r = K.val x := hr
              linear_combination hd' - K.val b * K.val b * hr'
            rcases hrb with h0 | h1
            · exact ⟨0, 0, by
                rw [show (a : AlgebraicClosure B) + (b : AlgebraicClosure B) * r = 0 from h0]
                simp⟩
            · have hrK : r = K.val (a / b) := by
                have hb' : K.val b ≠ 0 := (map_ne_zero_iff K.val K.val.injective).mpr hb
                rw [map_div₀]
                field_simp [hb']
                linear_combination -h1
              refine ⟨(a + b * (a / b))⁻¹, 0, ?_⟩
              change (K.val a + K.val b * r)⁻¹ = K.val (a + b * (a / b))⁻¹ + K.val 0 * r
              rw [hrK]
              simp only [map_inv₀, map_add, map_mul, map_div₀, map_zero, zero_mul, add_zero]
          · let denom : K := a * a - b * b * x
            refine ⟨a / denom, -b / denom, ?_⟩
            have hne : K.val denom ≠ 0 := (map_ne_zero_iff K.val K.val.injective).mpr hd
            have hprod : (K.val a + K.val b * r) *
                (K.val (a / denom) + K.val (-b / denom) * r) = 1 := by
              simp only [map_div₀, map_neg]
              field_simp [hne]
              have hden : K.val denom = K.val a * K.val a - K.val b * K.val b * K.val x := by
                simp only [denom, map_sub, map_mul]
              have hr' : r * r = K.val x := hr
              linear_combination -hden - K.val b * K.val b * hr'
            exact (eq_inv_of_mul_eq_one_right hprod).symm }
  let L' : IntermediateField B (AlgebraicClosure B) :=
    { L with algebraMap_mem' := fun b => ⟨algebraMap B K b, 0, by simp⟩ }
  have hle : IntermediateField.adjoin B ((K : Set (AlgebraicClosure B)) ∪ {r}) ≤ L' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro w (hwK | hwr)
    · exact ⟨⟨w, hwK⟩, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hwr
      exact ⟨0, 1, by simp [hwr]⟩
  exact hle z.2

private lemma sqrt_relation {K : IntermediateField B (AlgebraicClosure B)}
    (hK : IsFormallyReal K) (hmax : ∀ L, K ≤ L → IsFormallyReal L → L = K)
    {x : K} (hnsq : ¬ IsSquare x) :
    ∃ s₁ s₂ : K, IsSumSq s₁ ∧ IsSumSq s₂ ∧ s₁ ≠ 0 ∧ s₂ ≠ 0 ∧ s₁ + x * s₂ = 0 := by
  let p : (AlgebraicClosure B)[X] := X ^ 2 - C (x : AlgebraicClosure B)
  have hdeg : p.degree ≠ 0 := by
    have hnd : p.natDegree = 2 := by
      simp [p, natDegree_sub_C]
    rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]
    decide
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hdeg
  have hr2 : r * r = (x : AlgebraicClosure B) := by
    simp only [p, IsRoot.def, eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero] at hr
    simpa [sq] using hr
  have hr_not_mem : r ∉ K := by
    intro hmem
    apply hnsq
    refine ⟨⟨r, hmem⟩, Subtype.ext ?_⟩
    simpa using hr2.symm
  let L := IntermediateField.adjoin B ((K : Set (AlgebraicClosure B)) ∪ {r})
  have hKL : K ≤ L := fun w hw => IntermediateField.subset_adjoin B _ (Or.inl hw)
  have hneKL : L ≠ K := fun heq => hr_not_mem (heq ▸ IntermediateField.subset_adjoin B _ (Or.inr rfl))
  have hnotfr : ¬ IsFormallyReal L := fun hfr => hneKL (hmax L hKL hfr)
  obtain ⟨n, f, hf⟩ := isSumSq_iff_exists_fin.mp (isSumSq_neg_one_of_not_isFormallyReal hnotfr)
  have hdecomp : ∀ i : Fin n, ∃ a b : K,
      (f i : AlgebraicClosure B) = (a : AlgebraicClosure B) + (b : AlgebraicClosure B) * r :=
    fun i => mem_adjoin_sqrt B hr2 (f i)
  choose a b hab using hdecomp
  let s₁ : K := 1 + ∑ i, a i * a i
  let s₂ : K := ∑ i, b i * b i
  let c : K := ∑ i, 2 * (a i * b i)
  have hrel : K.val (s₁ + x * s₂) + K.val c * r = 0 := by
    have hval : (-1 : AlgebraicClosure B) = ∑ i : Fin n, (f i : AlgebraicClosure B) * (f i : AlgebraicClosure B) := by
      have h0 := congrArg Subtype.val hf
      simpa only [IntermediateField.coe_neg, IntermediateField.coe_one, IntermediateField.coe_sum,
        IntermediateField.coe_mul] using h0
    have hexp : ∑ i : Fin n, (f i : AlgebraicClosure B) * (f i : AlgebraicClosure B) =
        ∑ i : Fin n, (K.val (a i) * K.val (a i) + K.val x * (K.val (b i) * K.val (b i)) +
          2 * (K.val (a i) * K.val (b i)) * r) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (f i : AlgebraicClosure B) = K.val (a i) + K.val (b i) * r := hab i
      have hr' : r * r = K.val x := hr2
      rw [hi]
      linear_combination K.val (b i) * K.val (b i) * hr'
    rw [hexp, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hval
    have hstep : K.val (s₁ + x * s₂) + K.val c * r =
        1 + (∑ i, K.val (a i) * K.val (a i) +
          K.val x * ∑ i, K.val (b i) * K.val (b i) +
          (∑ i, 2 * (K.val (a i) * K.val (b i))) * r) := by
      simp only [s₁, s₂, c, map_add, map_mul, map_one, map_sum, map_ofNat]
      ring
    rw [hstep]
    linear_combination -hval
  have hc0 : c = 0 := by
    by_contra hc
    apply hr_not_mem
    have hr_eq : r = K.val (-(s₁ + x * s₂) / c) := by
      have hc' : K.val c ≠ 0 := (map_ne_zero_iff K.val K.val.injective).mpr hc
      simp only [map_div₀, map_neg]
      field_simp [hc']
      linear_combination hrel
    rw [hr_eq]
    exact (-(s₁ + x * s₂) / c).2
  have hs_eq : s₁ + x * s₂ = 0 := by
    apply K.val.injective
    rw [map_zero]
    simpa [hc0] using hrel
  have hs₁_sq : IsSumSq s₁ := by
    simpa only [s₁, one_mul] using IsSumSq.sq_add 1 (isSumSq_iff_exists_fin.mpr ⟨n, a, rfl⟩)
  have hs₂_sq : IsSumSq s₂ := isSumSq_iff_exists_fin.mpr ⟨n, b, rfl⟩
  have hs₁_ne : s₁ ≠ 0 := by
    intro h0
    haveI : IsFormallyReal K := hK
    have h10 : (1 : K) * 1 = 0 :=
      IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1)
        (isSumSq_iff_exists_fin.mpr ⟨n, a, rfl⟩) (by simpa [s₁] using h0)
    exact one_ne_zero (mul_self_eq_zero.mp h10)
  have hs₂_ne : s₂ ≠ 0 := fun h0 => hs₁_ne (by simpa [h0] using hs_eq)
  exact ⟨s₁, s₂, hs₁_sq, hs₂_sq, hs₁_ne, hs₂_ne, hs_eq⟩

private lemma poly_sum_sq_natDegree {K : Type*} [Field K] [IsFormallyReal K]
    (n : ℕ) (g : Fin n → K[X]) :
    ∃ M : ℕ, (1 + ∑ i, g i * g i).natDegree = 2 * M ∧
      ∀ i, g i ≠ 0 → (g i).natDegree ≤ M := by
  classical
  by_cases hzero : ∀ i, g i = 0
  · refine ⟨0, by simp [hzero], fun i hi => False.elim (hi (hzero i))⟩
  · push_neg at hzero
    let S : Finset (Fin n) := Finset.univ.filter (fun i => g i ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hzero
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let M : ℕ := S.sup (fun i => (g i).natDegree)
    have hle : ∀ i, g i ≠ 0 → (g i).natDegree ≤ M := fun i hi =>
      Finset.le_sup (f := fun j => (g j).natDegree) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    obtain ⟨i₀, hi₀S, hi₀M⟩ := Finset.exists_mem_eq_sup S hSne (fun i => (g i).natDegree)
    have hi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀S).2
    have hcoeff_ne : (1 + ∑ i, g i * g i).coeff (2 * M) ≠ 0 := by
      rw [coeff_add, show (∑ i, g i * g i).coeff (2 * M) = ∑ i, (g i * g i).coeff (2 * M) from
        map_sum (Polynomial.lcoeff K (2 * M)) _ _]
      have hterm : ∀ i, (g i * g i).coeff (2 * M) = ((g i).coeff M) * ((g i).coeff M) := by
        intro i
        by_cases hgi : g i = 0
        · simp [hgi]
        · have hdeg := hle i hgi
          by_cases heq : (g i).natDegree = M
          · rw [← heq, two_mul, ← natDegree_mul hgi hgi, ← leadingCoeff, leadingCoeff_mul,
              leadingCoeff]
          · have hlt : (g i).natDegree < M := lt_of_le_of_ne hdeg heq
            have h1 : (g i).coeff M = 0 := coeff_eq_zero_of_natDegree_lt hlt
            have h2 : (g i * g i).coeff (2 * M) = 0 := by
              apply coeff_eq_zero_of_natDegree_lt
              calc (g i * g i).natDegree ≤ (g i).natDegree + (g i).natDegree := natDegree_mul_le
                _ < M + M := add_lt_add hlt hlt
                _ = 2 * M := (two_mul M).symm
            rw [h1, h2, mul_zero]
      simp_rw [hterm]
      by_cases hM0 : M = 0
      · rw [hM0]
        simp only [mul_zero, coeff_one, ite_true]
        intro h0
        have h1 : (1 : K) * 1 = 0 :=
          IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1)
            (isSumSq_iff_exists_fin.mpr ⟨n, fun i => (g i).coeff 0, rfl⟩) (by simpa using h0)
        exact one_ne_zero (mul_self_eq_zero.mp h1)
      · have h10 : (1 : K[X]).coeff (2 * M) = 0 := by
          rw [coeff_one, ite_eq_right (by omega)]
        rw [h10, zero_add]
        intro h0
        have hi0_sq : (g i₀).coeff M * (g i₀).coeff M = 0 := by
          have hsplit : ∑ i : Fin n, (g i).coeff M * (g i).coeff M =
              (g i₀).coeff M * (g i₀).coeff M +
                ∑ i ∈ Finset.univ.erase i₀, (g i).coeff M * (g i).coeff M :=
            (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
          rw [hsplit] at h0
          have hrem : IsSumSq (∑ i ∈ Finset.univ.erase i₀, (g i).coeff M * (g i).coeff M) := by
            refine Finset.sum_induction _ (fun x => IsSumSq x) (fun _ _ ha hb => ha.add hb)
              IsSumSq.zero (fun i _ => IsSumSq.mul_self _)
          exact IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _) hrem h0
        have hlc : (g i₀).leadingCoeff = 0 := by
          rw [leadingCoeff, ← hi₀M]
          exact mul_self_eq_zero.mp hi0_sq
        exact leadingCoeff_ne_zero.mpr hi₀ hlc
    have hdeg_le : (1 + ∑ i, g i * g i).natDegree ≤ 2 * M := by
      apply natDegree_add_le_of_degree_le
      · rw [natDegree_one]; exact Nat.zero_le _
      · apply natDegree_sum_le_of_forall_le
        intro i _
        by_cases hgi : g i = 0
        · simp [hgi]
        · calc (g i * g i).natDegree ≤ (g i).natDegree + (g i).natDegree := natDegree_mul_le
            _ ≤ M + M := add_le_add (hle i hgi) (hle i hgi)
            _ = 2 * M := (two_mul M).symm
    exact ⟨M, le_antisymm hdeg_le (le_natDegree_of_ne_zero hcoeff_ne), hle⟩

private lemma odd_root_maximal {K : IntermediateField B (AlgebraicClosure B)}
    (hK : IsFormallyReal K) (hmax : ∀ L, K ≤ L → IsFormallyReal L → L = K) :
    ∀ (d : ℕ) (f : K[X]), f.natDegree = d → Odd d → ∃ x : K, f.IsRoot x := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro f hfd hodd
    have : IsFormallyReal K := hK
    have hf0 : f ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hfd
      have h0odd : Odd 0 := hfd ▸ hodd
      exact (by decide : ¬ Odd 0) h0odd
    by_cases hdeg1 : d = 1
    · rw [hdeg1] at hfd
      refine ⟨-f.coeff 0 / f.coeff 1, ?_⟩
      have h1 : f.coeff 1 ≠ 0 := by rw [← hfd]; exact leadingCoeff_ne_zero.mpr hf0
      rw [IsRoot.def, eq_X_add_C_of_natDegree_le_one hfd.le]
      simp [eval_add, eval_mul, eval_C, eval_X]
      field_simp [h1]
      ring
    · by_cases hirr : Irreducible f
      · -- Adjoin a root `α` of `f` in `AlgebraicClosure B`
        let f' : (AlgebraicClosure B)[X] := f.map (algebraMap K (AlgebraicClosure B))
        have hdeg' : f'.degree ≠ 0 := by
          have hn : f'.natDegree = d := by
            rw [natDegree_map_eq_of_injective (algebraMap K (AlgebraicClosure B)).injective, hfd]
          have hd0 : d ≠ 0 := by rintro rfl; exact (by decide : ¬ Odd 0) hodd
          have hf'0 : f' ≠ 0 := fun h => hd0 (by rw [← hn, h, natDegree_zero])
          rw [degree_eq_natDegree hf'0, hn]
          exact_mod_cast hd0
        obtain ⟨α, hα⟩ := IsAlgClosed.exists_root f' hdeg'
        have hα_eval : aeval α f = 0 := by
          simpa [f', aeval_def, eval_map, IsRoot.def] using hα
        have hα_not_mem : α ∉ K := by
          intro hmem
          have hroot : f.IsRoot ⟨α, hmem⟩ := by
            apply (algebraMap K (AlgebraicClosure B)).injective
            rw [map_zero, ← eval₂_hom, ← eval_map]
            simpa [f', IsRoot.def] using hα
          have hdvd : X - C ⟨α, hmem⟩ ∣ f := dvd_iff_isRoot.mpr hroot
          obtain ⟨q, hq⟩ := hdvd
          rcases hirr.isUnit_or_isUnit hq with hu | hu
          · have h0 := natDegree_eq_zero_of_isUnit hu
            rw [natDegree_X_sub_C] at h0
            exact one_ne_zero h0
          · have hq0 : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
            have : d = 1 := by
              rw [← hfd, hq, natDegree_mul (X_sub_C_ne_zero _) (IsUnit.ne_zero hu),
                natDegree_X_sub_C, hq0]
            exact hdeg1 this
        let L := IntermediateField.adjoin B ((K : Set (AlgebraicClosure B)) ∪ {α})
        have hKL : K ≤ L := fun w hw => IntermediateField.subset_adjoin B _ (Or.inl hw)
        have hneKL : L ≠ K := fun heq =>
          hα_not_mem (heq ▸ IntermediateField.subset_adjoin B _ (Or.inr rfl))
        have hnotfr : ¬ IsFormallyReal L := fun hfr => hneKL (hmax L hKL hfr)
        obtain ⟨n, u, hu⟩ := isSumSq_iff_exists_fin.mp (isSumSq_neg_one_of_not_isFormallyReal hnotfr)
        have hα_int : IsIntegral K α := by
          refine ⟨C f.leadingCoeff⁻¹ * f, ?_, ?_⟩
          · exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0))
          · rw [eval₂_mul, eval₂_C]
            have : eval₂ (algebraMap K (AlgebraicClosure B)) α f = 0 := hα_eval
            rw [this, mul_zero]
        have hmin_eq : minpoly K α = C f.leadingCoeff⁻¹ * f := by
          refine (minpoly.eq_of_irreducible_of_monic ?_ ?_ ?_).symm
          · have huC : IsUnit (C f.leadingCoeff⁻¹ : K[X]) :=
              (isUnit_C).mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)))
            exact (Associated.irreducible ⟨huC.unit, by simp [mul_comm]⟩ hirr)
          · rw [map_mul, aeval_C, hα_eval, mul_zero]
          · exact monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0))
        have hrep : ∀ z : L, ∃ g : K[X], g.natDegree < d ∧ aeval α g = (z : AlgebraicClosure B) := by
          intro z
          let M : Subfield (AlgebraicClosure B) :=
            (IntermediateField.adjoin K ({α} : Set (AlgebraicClosure B))).toSubfield
          let M' : IntermediateField B (AlgebraicClosure B) :=
            { M with algebraMap_mem' := fun b =>
                IntermediateField.algebraMap_mem (IntermediateField.adjoin K {α}) (algebraMap B K b) }
          have hLM : L ≤ M' := by
            rw [IntermediateField.adjoin_le_iff]
            rintro w (hwK | hwα)
            · exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K {α}) ⟨w, hwK⟩
            · rw [Set.mem_singleton_iff] at hwα
              exact hwα ▸ IntermediateField.subset_adjoin K _ rfl
          have hzM : (z : AlgebraicClosure B) ∈ (IntermediateField.adjoin K ({α} : Set (AlgebraicClosure B))).toSubalgebra :=
            hLM z.2
          rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα_int.isAlgebraic,
            Algebra.adjoin_singleton_eq_range_aeval] at hzM
          obtain ⟨p0, hp0⟩ := hzM
          refine ⟨p0 % f, ?_, ?_⟩
          · by_cases hr0 : p0 % f = 0
            · rw [hr0, natDegree_zero]
              rcases hodd with ⟨k, rfl⟩; omega
            · rw [← hfd]; exact natDegree_lt_natDegree hr0 (degree_mod_lt p0 hf0)
          · have hdiv : f * (p0 / f) + p0 % f = p0 := EuclideanDomain.div_add_mod p0 f
            have heval := congrArg (aeval α) hdiv
            rw [map_add, map_mul, hα_eval, zero_mul, zero_add] at heval
            exact heval.trans hp0
        choose g hg_deg hg_eq using fun i => hrep (u i)
        let S : K[X] := 1 + ∑ i, g i * g i
        have hSα : aeval α S = 0 := by
          simp only [S, map_add, map_one, map_sum, map_mul, hg_eq]
          have hval := congrArg Subtype.val hu
          simp only [IntermediateField.coe_neg, IntermediateField.coe_one, IntermediateField.coe_sum,
            IntermediateField.coe_mul] at hval
          linear_combination -hval
        have hfdvd : f ∣ S := by
          have hm : minpoly K α ∣ S := minpoly.dvd K α hSα
          rw [hmin_eq] at hm
          exact (dvd_mul_left f (C f.leadingCoeff⁻¹)).trans hm
        obtain ⟨q, hSq⟩ := hfdvd
        obtain ⟨M, hSdeg, hgle⟩ := poly_sum_sq_natDegree n g
        have hS0 : S ≠ 0 := by
          intro h0
          have hconst : (1 : K) + ∑ i, (g i).eval 0 * (g i).eval 0 = 0 := by
            have := congrArg (evalRingHom 0) h0
            simpa only [S, map_add, map_one, map_sum, map_mul, map_zero, coe_evalRingHom] using this
          have h10 : (1 : K) * 1 = 0 :=
            IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1)
              (isSumSq_iff_exists_fin.mpr ⟨n, fun i => (g i).eval 0, rfl⟩) (by simpa using hconst)
          exact one_ne_zero (mul_self_eq_zero.mp h10)
        have hq0 : q ≠ 0 := fun h0 => hS0 (by simp [hSq, h0])
        have hdeg_add : d + q.natDegree = 2 * M := by
          rw [← hfd, ← natDegree_mul hf0 hq0, ← hSq, hSdeg]
        have hd_pos : 0 < d := by rcases hodd with ⟨k, rfl⟩; omega
        have hM_lt : M < d := by
          by_cases hM0 : M = 0
          · omega
          · by_contra! hge
            have hS_lt : S.natDegree < 2 * d := by
              have hle' : S.natDegree ≤ 2 * (d - 1) := by
                apply natDegree_add_le_of_degree_le
                · rw [natDegree_one]; exact Nat.zero_le _
                · apply natDegree_sum_le_of_forall_le
                  intro i _
                  by_cases hgi : g i = 0
                  · simp [hgi]
                  · have := hg_deg i
                    calc (g i * g i).natDegree ≤ (g i).natDegree + (g i).natDegree := natDegree_mul_le
                      _ ≤ (d - 1) + (d - 1) := by omega
                      _ = 2 * (d - 1) := by omega
              omega
            rw [hSdeg] at hS_lt
            omega
        have hq_lt : q.natDegree < d := by omega
        have hq_odd : Odd q.natDegree := by
          rcases hodd with ⟨k, rfl⟩
          have hMk : 2 * k + 1 ≤ 2 * M := by omega
          exact ⟨M - k - 1, by omega⟩
        obtain ⟨β, hβ⟩ := ih q.natDegree hq_lt q rfl hq_odd
        exfalso
        have hSβ : (1 : K) + ∑ i, (g i).eval β * (g i).eval β = 0 := by
          have h0 : evalRingHom β S = 0 := by
            change S.eval β = 0
            rw [hSq, eval_mul, hβ, mul_zero]
          simpa only [S, map_add, map_one, map_sum, map_mul, coe_evalRingHom] using h0
        have h10 : (1 : K) * 1 = 0 :=
          IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1)
            (isSumSq_iff_exists_fin.mpr ⟨n, fun i => (g i).eval β, rfl⟩) (by simpa using hSβ)
        exact one_ne_zero (mul_self_eq_zero.mp h10)
      · -- Reducible: split `f = p * q` with strictly smaller degrees, one of which is odd
        have hnu : ¬ IsUnit f := fun hu => by
          have := natDegree_eq_zero_of_isUnit hu
          rw [hfd] at this; subst this; exact (by decide : ¬ Odd 0) hodd
        rw [irreducible_iff] at hirr
        push_neg at hirr
        obtain ⟨p, q, hpq, hpu, hqu⟩ := hirr hnu
        have hp0 : p ≠ 0 := fun h => hf0 (by simp [hpq, h])
        have hq0 : q ≠ 0 := fun h => hf0 (by simp [hpq, h])
        have hp_pos : 0 < p.natDegree :=
          Nat.pos_of_ne_zero fun h => hpu (isUnit_iff_degree_eq_zero.mpr (by
            rw [degree_eq_natDegree hp0, h]; rfl))
        have hq_pos : 0 < q.natDegree :=
          Nat.pos_of_ne_zero fun h => hqu (isUnit_iff_degree_eq_zero.mpr (by
            rw [degree_eq_natDegree hq0, h]; rfl))
        have hsum : p.natDegree + q.natDegree = d := by
          rw [← hfd, hpq, natDegree_mul hp0 hq0]
        rcases Nat.even_or_odd p.natDegree with hp_even | hp_odd
        · have hq_odd : Odd q.natDegree := by
            rcases hp_even with ⟨a, ha⟩
            rcases hodd with ⟨b, hb⟩
            exact ⟨b - a, by omega⟩
          obtain ⟨x, hx⟩ := ih q.natDegree (by omega) q rfl hq_odd
          exact ⟨x, by rw [hpq, IsRoot.def, eval_mul, hx, mul_zero]⟩
        · obtain ⟨x, hx⟩ := ih p.natDegree (by omega) p rfl hp_odd
          exact ⟨x, by rw [hpq, IsRoot.def, eval_mul, hx, zero_mul]⟩

/-- **Artin–Schreier Real Closure Theorem:** Every formally real field `B` embeds into a
real closed field `K` (an algebraic extension inside `AlgebraicClosure B`). -/
theorem exists_realClosed_extension :
    ∃ K : IntermediateField B (AlgebraicClosure B), IsRealClosed K := by
  obtain ⟨K, hK, hmax⟩ := exists_maximal_formallyReal B
  haveI : IsFormallyReal K := hK
  refine ⟨K, ?_⟩
  refine { toIsSemireal := isSemireal_of_isFormallyReal, isSquare_or_isSquare_neg := ?_, exists_isRoot_of_odd_natDegree := ?_ }
  · intro x
    by_contra! h
    obtain ⟨s₁, s₂, hs₁, hs₂, hs₁0, hs₂0, hseq⟩ := sqrt_relation B hK hmax h.1
    obtain ⟨t₁, t₂, ht₁, ht₂, ht₁0, ht₂0, hteq⟩ := sqrt_relation B hK hmax h.2
    have hcomb : t₂ * s₁ + s₂ * t₁ = 0 := by linear_combination t₂ * hseq + s₂ * hteq
    have hz : t₂ * s₁ = 0 :=
      IsFormallyReal.eq_zero_of_add_right (ht₂.mul hs₁) (hs₂.mul ht₁) hcomb
    exact (mul_ne_zero ht₂0 hs₁0) hz
  · intro f hf
    exact odd_root_maximal B hK hmax f.natDegree f rfl hf

end Existence

end
end CRNT.RatioClosure.RealClosed
