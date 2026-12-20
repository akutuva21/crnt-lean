import CRNT.Design.RealClosure
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Splits

/-!
# Polynomial Intermediate Value Theorem and Rolle's Theorem over Any Real Closed Field

For any real closed field `K` (`[Field K] [IsRealClosed K]`), equipped with its canonical
strictly ordered field structure `realClosedLinearOrder K`:

1. **Laplace's algebraic Fundamental Theorem of Algebra:** every nonconstant `f : K[X]` has a
   root in `K⟮I⟯ ⊆ AlgebraicClosure K` (where `I² = -1`).
2. **Real factorization (`exists_linear_or_pos_quad_factor`):** every nonconstant `f : K[X]` has
   either a linear factor `X - C r` or a strictly positive quadratic factor
   `(X - C u)^2 + C (v^2)` with `v ≠ 0`.
3. **Polynomial IVT (`exists_isRoot_of_sign_change`):** if `a < b` and `f.eval a * f.eval b < 0`,
   then `f` has a root in `(a, b)`.
4. **Polynomial Rolle's Theorem (`exists_deriv_isRoot_of_eq`):** if `a < b` and
   `f.eval a = f.eval b`, then `derivative f` has a root in `(a, b)`.
5. **Monotonicity and root uniqueness** on intervals where `derivative f ≠ 0`.
-/

namespace CRNT.RatioClosure.RealClosed

open Polynomial IntermediateField

noncomputable section

section LaplaceFTA

variable {K : Type*} [Field K] [IsRealClosed K]

private lemma isFormallyReal_K : IsFormallyReal K := isFormallyReal_of_isRealClosed

private lemma charZero_of_isRealClosed : CharZero K := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  infer_instance

private lemma two_ne_zero_K : (2 : K) ≠ 0 := by
  haveI : CharZero K := charZero_of_isRealClosed
  exact two_ne_zero

/-- Square roots exist in `K⟮I⟯` where `I² = -1` in `AlgebraicClosure K`. -/
private lemma exists_sq_in_adjoin_I {I : AlgebraicClosure K} (hI : I * I = -1)
    (a b : K) :
    ∃ u v : K, (algebraMap K (AlgebraicClosure K) u + algebraMap K (AlgebraicClosure K) v * I) ^ 2 =
      algebraMap K (AlgebraicClosure K) a + algebraMap K (AlgebraicClosure K) b * I := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  have h2 : (0 : K) < 2 := by norm_num
  have hsq_ab : IsSquare (a * a + b * b) := isSquare_add ⟨a, rfl⟩ ⟨b, rfl⟩
  obtain ⟨r₀, hr₀⟩ := hsq_ab
  let r : K := if 0 ≤ r₀ then r₀ else -r₀
  have hr_nn : 0 ≤ r := by
    dsimp only [r]; split_ifs with h
    · exact h
    · exact neg_nonneg.mpr (le_of_not_ge h)
  have hr2 : r * r = a * a + b * b := by
    dsimp only [r]; split_ifs <;> simp [← hr₀]
  have hra_nn : 0 ≤ (r + a) / 2 := by
    apply div_nonneg _ h2.le
    have h1 : a * a ≤ r * r := by rw [hr2]; linarith [mul_self_nonneg b]
    by_contra! hlt
    have hneg : r < -a := by linarith
    have : r * r < (-a) * (-a) := mul_lt_mul'' hneg hneg hr_nn hr_nn
    linarith [show (-a) * (-a) = a * a by ring]
  have hrma_nn : 0 ≤ (r - a) / 2 := by
    apply div_nonneg _ h2.le
    have h1 : a * a ≤ r * r := by rw [hr2]; linarith [mul_self_nonneg b]
    by_contra! hlt
    have hneg : r < a := by linarith
    have : r * r < a * a := mul_lt_mul'' hneg hneg hr_nn hr_nn
    linarith
  obtain ⟨u₀, hu₀⟩ := IsRealClosed.nonneg_iff_isSquare.mp hra_nn
  obtain ⟨v₀, hv₀⟩ := IsRealClosed.nonneg_iff_isSquare.mp hrma_nn
  let u : K := if 0 ≤ u₀ then u₀ else -u₀
  let v₁ : K := if 0 ≤ v₀ then v₀ else -v₀
  have hu2 : u * u = (r + a) / 2 := by dsimp only [u]; split_ifs <;> simp [← hu₀]
  have hv₁2 : v₁ * v₁ = (r - a) / 2 := by dsimp only [v₁]; split_ifs <;> simp [← hv₀]
  have huv_sq : (2 * u * v₁) * (2 * u * v₁) = b * b := by
    have h4 : (2 * u * v₁) * (2 * u * v₁) = 4 * (u * u) * (v₁ * v₁) := by ring
    rw [h4, hu2, hv₁2]
    have h2ne : (2 : K) ≠ 0 := h2.ne'
    field_simp [h2ne]
    linear_combination 4 * hr2
  have huv_eq : 2 * u * v₁ = b ∨ 2 * u * v₁ = -b := by
    have h0 : (2 * u * v₁ - b) * (2 * u * v₁ + b) = 0 := by linear_combination huv_sq
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  rcases huv_eq with hpos | hneg
  · refine ⟨u, v₁, ?_⟩
    have h1 : u * u - v₁ * v₁ = a := by rw [hu2, hv₁2]; ring
    have h1' : algebraMap K (AlgebraicClosure K) u * algebraMap K _ u -
        algebraMap K _ v₁ * algebraMap K _ v₁ = algebraMap K _ a := by
      rw [← map_mul, ← map_mul, ← map_sub, h1]
    have h2' : 2 * algebraMap K (AlgebraicClosure K) u * algebraMap K _ v₁ = algebraMap K _ b := by
      rw [← map_ofNat (algebraMap K _), ← map_mul, ← map_mul, hpos]
    calc (algebraMap K (AlgebraicClosure K) u + algebraMap K _ v₁ * I) ^ 2
        = algebraMap K _ u * algebraMap K _ u +
            (algebraMap K _ v₁ * algebraMap K _ v₁) * (I * I) +
            (2 * algebraMap K _ u * algebraMap K _ v₁) * I := by ring
      _ = (algebraMap K _ u * algebraMap K _ u - algebraMap K _ v₁ * algebraMap K _ v₁) +
            (2 * algebraMap K _ u * algebraMap K _ v₁) * I := by rw [hI]; ring
      _ = algebraMap K _ a + algebraMap K _ b * I := by rw [h1', h2']
  · refine ⟨u, -v₁, ?_⟩
    have h1 : u * u - v₁ * v₁ = a := by rw [hu2, hv₁2]; ring
    have h1' : algebraMap K (AlgebraicClosure K) u * algebraMap K _ u -
        algebraMap K _ v₁ * algebraMap K _ v₁ = algebraMap K _ a := by
      rw [← map_mul, ← map_mul, ← map_sub, h1]
    have h2' : 2 * algebraMap K (AlgebraicClosure K) u * algebraMap K _ v₁ = -algebraMap K _ b := by
      rw [← map_ofNat (algebraMap K _), ← map_mul, ← map_mul, hneg, map_neg]
    calc (algebraMap K (AlgebraicClosure K) u + algebraMap K _ (-v₁) * I) ^ 2
        = algebraMap K _ u * algebraMap K _ u +
            (algebraMap K _ v₁ * algebraMap K _ v₁) * (I * I) -
            (2 * algebraMap K _ u * algebraMap K _ v₁) * I := by rw [map_neg]; ring
      _ = (algebraMap K _ u * algebraMap K _ u - algebraMap K _ v₁ * algebraMap K _ v₁) -
            (2 * algebraMap K _ u * algebraMap K _ v₁) * I := by rw [hI]; ring
      _ = algebraMap K _ a + algebraMap K _ b * I := by rw [h1', h2']; ring

/-- Every element of `K⟮I⟯` has the form `a + b * I` with `a, b : K`. -/
private lemma mem_adjoin_I_iff {I : AlgebraicClosure K} (hI : I * I = -1)
    (z : AlgebraicClosure K) :
    z ∈ K⟮I⟯ ↔ ∃ a b : K, z = algebraMap K (AlgebraicClosure K) a +
      algebraMap K (AlgebraicClosure K) b * I := by
  constructor
  · intro hz
    let L : IntermediateField K (AlgebraicClosure K) :=
      { carrier := { w | ∃ a b : K, w = algebraMap K _ a + algebraMap K _ b * I }
        mul_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          refine ⟨a₁ * a₂ - b₁ * b₂, a₁ * b₂ + b₁ * a₂, ?_⟩
          simp only [map_sub, map_add, map_mul]
          linear_combination algebraMap K (AlgebraicClosure K) b₁ *
            algebraMap K (AlgebraicClosure K) b₂ * hI
        add_mem' := by
          rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
          exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
        inv_mem' := by
          rintro _ ⟨a, b, rfl⟩
          by_cases hab : a * a + b * b = 0
          · haveI : IsFormallyReal K := isFormallyReal_K
            have ha0 : a = 0 := mul_self_eq_zero.mp
              (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self a) (IsSumSq.mul_self b) hab)
            have hb0 : b = 0 := mul_self_eq_zero.mp (by simpa [ha0] using hab)
            exact ⟨0, 0, by simp [ha0, hb0]⟩
          · let d : K := a * a + b * b
            refine ⟨a / d, -b / d, ?_⟩
            have hd' : algebraMap K (AlgebraicClosure K) d ≠ 0 :=
              (map_ne_zero_iff _ (algebraMap K _).injective).mpr hab
            have hprod : (algebraMap K (AlgebraicClosure K) a + algebraMap K _ b * I) *
                (algebraMap K _ (a / d) + algebraMap K _ (-b / d) * I) = 1 := by
              simp only [map_div₀, map_neg]
              field_simp [hd']
              have hdm : algebraMap K (AlgebraicClosure K) d =
                  algebraMap K _ a * algebraMap K _ a + algebraMap K _ b * algebraMap K _ b := by
                simp only [d, map_add, map_mul]
              linear_combination -hdm - algebraMap K (AlgebraicClosure K) b *
                algebraMap K (AlgebraicClosure K) b * hI
            exact (eq_inv_of_mul_eq_one_right hprod).symm
        algebraMap_mem' := fun a => ⟨a, 0, by simp⟩ }
    have hle : K⟮I⟯ ≤ L := IntermediateField.adjoin_simple_le_iff.mpr ⟨0, 1, by simp⟩
    exact hle hz
  · rintro ⟨a, b, rfl⟩
    exact K⟮I⟯.add_mem (K⟮I⟯.algebraMap_mem a)
      (K⟮I⟯.mul_mem (K⟮I⟯.algebraMap_mem b) (IntermediateField.mem_adjoin_simple_self K I))

/-- Every element of `K⟮I⟯` is a square in `K⟮I⟯`. -/
private lemma isSquare_in_adjoin_I {I : AlgebraicClosure K} (hI : I * I = -1)
    {z : AlgebraicClosure K} (hz : z ∈ K⟮I⟯) :
    ∃ w ∈ K⟮I⟯, w ^ 2 = z := by
  obtain ⟨a, b, rfl⟩ := (mem_adjoin_I_iff hI _).mp hz
  obtain ⟨u, v, huv⟩ := exists_sq_in_adjoin_I hI a b
  exact ⟨algebraMap K _ u + algebraMap K _ v * I,
    (mem_adjoin_I_iff hI _).mpr ⟨u, v, rfl⟩, huv⟩

/-- If `x + y ∈ K⟮I⟯` and `x * y ∈ K⟮I⟯`, then `x ∈ K⟮I⟯`. -/
private lemma mem_adjoin_I_of_sum_mul {I : AlgebraicClosure K} (hI : I * I = -1)
    {x y : AlgebraicClosure K} (hsum : x + y ∈ K⟮I⟯) (hmul : x * y ∈ K⟮I⟯) :
    x ∈ K⟮I⟯ := by
  have hdisc : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
  have hdisc_mem : (x - y) ^ 2 ∈ K⟮I⟯ := by
    rw [hdisc, sq]
    exact K⟮I⟯.sub_mem (K⟮I⟯.mul_mem hsum hsum)
      (K⟮I⟯.mul_mem (K⟮I⟯.algebraMap_mem 4) hmul)
  obtain ⟨w, hw, hw2⟩ := isSquare_in_adjoin_I hI hdisc_mem
  have hdiff : x - y = w ∨ x - y = -w := by
    have h0 : (x - y - w) * (x - y + w) = 0 := by linear_combination -hw2
    rcases mul_eq_zero.mp h0 with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  have h2ne : (2 : AlgebraicClosure K) ≠ 0 := by
    have : (algebraMap K (AlgebraicClosure K)) 2 ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K _).injective).mpr two_ne_zero_K
    simpa using this
  rcases hdiff with h | h
  · have hx : x = ((x + y) + w) / 2 := by field_simp [h2ne]; linear_combination h
    rw [hx]
    exact K⟮I⟯.div_mem (K⟮I⟯.add_mem hsum hw) (K⟮I⟯.algebraMap_mem 2)
  · have hx : x = ((x + y) - w) / 2 := by field_simp [h2ne]; linear_combination h
    rw [hx]
    exact K⟮I⟯.div_mem (K⟮I⟯.sub_mem hsum hw) (K⟮I⟯.algebraMap_mem 2)

/-- Symmetric polynomial lemma: if `p : MvPolynomial (Fin n) K` is symmetric and
`α : Fin n → AlgebraicClosure K` are the roots of a monic `f : K[X]`, then
`MvPolynomial.aeval α p` lies in the image of `algebraMap K (AlgebraicClosure K)`. -/
private lemma aeval_symmetric_mem_range {n : ℕ} {f : K[X]} (_hdeg : f.natDegree = n)
    {α : Fin n → AlgebraicClosure K}
    (hsplit : f.map (algebraMap K (AlgebraicClosure K)) = ∏ i : Fin n, (X - C (α i)))
    {p : MvPolynomial (Fin n) K} (hp : p.IsSymmetric) :
    ∃ c : K, MvPolynomial.aeval α p = algebraMap K (AlgebraicClosure K) c := by
  let s : Multiset (AlgebraicClosure K) := Finset.univ.val.map α
  have hscard : s.card = n := by simp [s]
  have hsprod : (s.map (fun t => X - C t)).prod = f.map (algebraMap K (AlgebraicClosure K)) := by
    rw [hsplit]
    simp only [s, Finset.prod_eq_multiset_prod, Multiset.map_map]
    rfl
  have hesymm : ∀ i : Fin n, ∃ c : K,
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) K (i.1 + 1)) =
        algebraMap K (AlgebraicClosure K) c := by
    intro i
    let k := i.1 + 1
    have hkn : k ≤ n := i.2
    refine ⟨(-1) ^ k * f.coeff (n - k), ?_⟩
    have hvieta := Multiset.prod_X_sub_C_coeff s (k := n - k) (by rw [hscard]; omega)
    rw [hsprod, hscard, show n - (n - k) = k by omega, coeff_map] at hvieta
    have hmv : MvPolynomial.aeval α (MvPolynomial.esymm (Fin n) K k) = s.esymm k :=
      MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) K k α
    rw [hmv, map_mul, map_pow, map_neg, map_one, hvieta]
    rw [← mul_assoc, ← pow_add, show k + k = 2 * k by omega, pow_mul, neg_one_sq, one_pow, one_mul]
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (n := n) K (by simp) ⟨p, hp⟩
  have hval : p = MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) K (i + 1)) q := by
    have := congrArg Subtype.val hq
    simpa [MvPolynomial.esymmAlgHom_apply] using this.symm
  choose c hc using hesymm
  refine ⟨MvPolynomial.aeval c q, ?_⟩
  rw [hval]
  have hcomp : (MvPolynomial.aeval α).comp
      (MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) K (i + 1))) =
      (Algebra.ofId K (AlgebraicClosure K)).comp (MvPolynomial.aeval c) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [hc i]
  exact AlgHom.congr_fun hcomp q

/-- The universal Laplace pair-product polynomial over `MvPolynomial (Fin n) K` has symmetric
coefficients. -/
private lemma laplace_poly_isSymmetric (n : ℕ) (t : K) (k : ℕ) :
    ((∏ p : { p : Fin n × Fin n // p.1 < p.2 },
      (X - C (MvPolynomial.X p.1.1 + MvPolynomial.X p.1.2 +
        MvPolynomial.C t * MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 :
        MvPolynomial (Fin n) K))).coeff k).IsSymmetric := by
  intro σ
  let R := MvPolynomial (Fin n) K
  let f : Fin n → Fin n → R := fun i j =>
    MvPolynomial.X i + MvPolynomial.X j + MvPolynomial.C t * MvPolynomial.X i * MvPolynomial.X j
  have hf_comm : ∀ i j, f i j = f j i := fun i j => by simp only [f]; ring
  have hf_ren : ∀ i j, MvPolynomial.rename σ (f i j) = f (σ i) (σ j) := fun i j => by
    simp [f]
  let P : R[X] := ∏ p : { p : Fin n × Fin n // p.1 < p.2 }, (X - C (f p.1.1 p.1.2))
  change (MvPolynomial.rename σ).toRingHom (P.coeff k) = P.coeff k
  rw [← Polynomial.coeff_map]
  refine congrArg (fun q : R[X] => q.coeff k) ?_
  simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hf_ren]
  -- Reindex the product over unordered pairs `{i, j}` via `σ`
  let e : { p : Fin n × Fin n // p.1 < p.2 } ≃ { p : Fin n × Fin n // p.1 < p.2 } :=
    { toFun := fun p =>
        if h : σ p.1.1 < σ p.1.2 then ⟨(σ p.1.1, σ p.1.2), h⟩
        else ⟨(σ p.1.2, σ p.1.1), lt_of_le_of_ne (le_of_not_gt h) (fun heq =>
          p.2.ne' (σ.injective heq))⟩
      invFun := fun p =>
        if h : σ.symm p.1.1 < σ.symm p.1.2 then ⟨(σ.symm p.1.1, σ.symm p.1.2), h⟩
        else ⟨(σ.symm p.1.2, σ.symm p.1.1), lt_of_le_of_ne (le_of_not_gt h) (fun heq =>
          p.2.ne' (σ.symm.injective heq))⟩
      left_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        dsimp only
        split_ifs with h1 h2 h3
        · simp
        · exfalso; exact h2 (by simpa using hij)
        · exfalso; exact (lt_asymm hij) (by simpa using h3)
        · simp
      right_inv := fun ⟨⟨i, j⟩, hij⟩ => by
        dsimp only
        split_ifs with h1 h2 h3
        · simp
        · exfalso; exact h2 (by simpa using hij)
        · exfalso; exact (lt_asymm hij) (by simpa using h3)
        · simp }
  refine Fintype.prod_equiv e
    (fun p : { p : Fin n × Fin n // p.1 < p.2 } => (X - C (f (σ p.1.1) (σ p.1.2)) : R[X]))
    (fun p : { p : Fin n × Fin n // p.1 < p.2 } => (X - C (f p.1.1 p.1.2) : R[X])) (fun p => ?_)
  simp only [e, Equiv.coe_fn_mk]
  split_ifs with h
  · rfl
  · simp [hf_comm]

/-- **Laplace's Algebraic Fundamental Theorem of Algebra:** For every real closed field `K` and
`I² = -1` in `AlgebraicClosure K`, every monic polynomial `f : K[X]` of positive degree has a
root in `K⟮I⟯`. -/
private lemma laplace_exists_root_in_adjoin_I {I : AlgebraicClosure K} (hI : I * I = -1) :
    ∀ (k : ℕ) (m : ℕ), Odd m →
      ∀ (f : K[X]), f.Monic → f.natDegree = 2 ^ k * m →
        ∃ z ∈ K⟮I⟯, aeval z f = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hm f _ hdeg
    rw [pow_zero, one_mul] at hdeg
    obtain ⟨r, hr⟩ := IsRealClosed.exists_isRoot_of_odd_natDegree (hdeg ▸ hm)
    refine ⟨algebraMap K (AlgebraicClosure K) r, K⟮I⟯.algebraMap_mem r, ?_⟩
    rw [aeval_algebraMap_apply]
    have hr' : aeval r f = 0 := by simpa [aeval_def] using hr
    rw [hr', map_zero]
  | succ k ih =>
    intro m hm f hmon hdeg
    set n := 2 ^ (k + 1) * m with hn_def
    have hn_pos : 0 < n := by
      have : 0 < m := by rcases hm with ⟨r, rfl⟩; omega
      positivity
    -- Split `f` over `AlgebraicClosure K` into `n` linear factors
    let fE : (AlgebraicClosure K)[X] := f.map (algebraMap K (AlgebraicClosure K))
    have hfE_mon : fE.Monic := hmon.map _
    have hfE_deg : fE.natDegree = n := by
      rw [natDegree_map_eq_of_injective (algebraMap K _).injective, hdeg]
    have hcard_roots : fE.roots.card = n := by
      rw [← hfE_deg]
      exact Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits fE)
    have hsplit_ms : fE = (fE.roots.map (fun r => X - C r)).prod := by
      have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
        (Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits fE))
      rw [hfE_mon.leadingCoeff, map_one, one_mul] at h1
      exact h1.symm
    -- Enumerate the multiset of roots as `α : Fin n → AlgebraicClosure K`
    let L := fE.roots.toList
    have hLlen : L.length = n := by simp [L, hcard_roots]
    let α : Fin n → AlgebraicClosure K := fun i => L[i.1]'(by omega)
    have hsplit : fE = ∏ i : Fin n, (X - C (α i)) := by
      rw [hsplit_ms]
      have hms : fE.roots = Finset.univ.val.map α := by
        have hlist : List.ofFn α = L := by
          apply List.ext_getElem (by simp [hLlen])
          intro i h1 h2; simp [α]
        rw [← Multiset.coe_toList fE.roots]
        change (L : Multiset (AlgebraicClosure K)) = _
        rw [← hlist, List.ofFn_eq_map]
        rfl
      rw [hms, Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    -- For every `t : K`, construct `g_t : K[X]` whose roots are `α i + α j + t * α i * α j` (`i < j`)
    let Pairs := { p : Fin n × Fin n // p.1 < p.2 }
    have hcard_pairs : Fintype.card Pairs = 2 ^ k * (m * (n - 1)) := by
      have hbij : Fintype.card Pairs = n.choose 2 := by
        have h1 : Fintype.card Pairs = (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).card := by
          rw [Fintype.card_subtype]
        rw [h1, Finset.card_filter]
        -- Standard count of pairs `i < j` in `Fin n` is `n * (n - 1) / 2`
        have hsum : ∑ p : Fin n × Fin n, (if p.1 < p.2 then 1 else 0) =
            ∑ i : Fin n, (n - 1 - i.1) := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.card_filter]
          have : (Finset.univ.filter (fun j : Fin n => i < j)).card = n - 1 - i.1 := by
            have hbi : Finset.univ.filter (fun j : Fin n => i < j) =
                (Finset.Ioo i.1 n).attach.map ⟨fun x => ⟨x.1, (Finset.mem_Ioo.mp x.2).2⟩,
                  fun a b h => Subtype.ext (by simpa using congrArg Fin.val h)⟩ := by
              ext j
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
                Finset.mem_attach, Function.Embedding.coeFn_mk, Fin.ext_iff, Finset.mem_Ioo]
              constructor
              · intro hj
                exact ⟨⟨j.1, Finset.mem_Ioo.mpr ⟨hj, j.2⟩⟩, rfl⟩
              · rintro ⟨⟨v, hv⟩, rfl⟩
                exact (Finset.mem_Ioo.mp hv).1
            rw [hbi, Finset.card_map, Finset.card_attach, Nat.card_Ioo]
            omega
          exact this
        rw [hsum]
        have htri : 2 * ∑ i : Fin n, (n - 1 - i.1) = n * (n - 1) := by
          have hrev : ∑ i : Fin n, (n - 1 - i.1) = ∑ i : Fin n, i.1 := by
            refine Fintype.sum_equiv (Fin.revPerm) _ _ fun i => ?_
            simp [Fin.val_rev]
            omega
          rw [hrev]
          have hfin : ∑ i : Fin n, i.1 = ∑ i ∈ Finset.range n, i :=
            Fin.sum_univ_eq_sum_range (fun i => i) n
          rw [hfin]
          have := Finset.sum_range_id_mul_two n
          omega
        rw [Nat.choose_two_right]
        omega
      rw [hbij, Nat.choose_two_right, hn_def, pow_succ]
      have : 2 ^ k * 2 * m * (2 ^ k * 2 * m - 1) / 2 = 2 ^ k * (m * (2 ^ k * 2 * m - 1)) := by
        have hmul : 2 ^ k * 2 * m * (2 ^ k * 2 * m - 1) =
            2 * (2 ^ k * (m * (2 ^ k * 2 * m - 1))) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
      exact this
    have hodd_prod : Odd (m * (n - 1)) := by
      apply Odd.mul hm
      have hpos : 1 ≤ 2 ^ k * m := Nat.mul_pos (by positivity) (by rcases hm with ⟨r, rfl⟩; omega)
      refine ⟨2 ^ k * m - 1, ?_⟩
      have hn2 : n = 2 * (2 ^ k * m) := by rw [hn_def, pow_succ]; ring
      omega
    have hpair_of_t : ∀ t : K, ∃ p : Pairs,
        α p.1.1 + α p.1.2 + algebraMap K _ t * α p.1.1 * α p.1.2 ∈ K⟮I⟯ := by
      intro t
      let U : (MvPolynomial (Fin n) K)[X] :=
        ∏ p : Pairs, (X - C (MvPolynomial.X p.1.1 + MvPolynomial.X p.1.2 +
          MvPolynomial.C t * MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2))
      have hU_mon : U.Monic := monic_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)
      have hU_deg : U.natDegree = Fintype.card Pairs := by
        rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
        simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      have hcoeffK : ∀ j : ℕ, ∃ c : K,
          MvPolynomial.aeval α (U.coeff j) = algebraMap K (AlgebraicClosure K) c := fun j =>
        aeval_symmetric_mem_range hdeg hsplit (laplace_poly_isSymmetric n t j)
      choose coeffK hcoeffK_eq using hcoeffK
      let gt : K[X] := ∑ j ∈ Finset.range (Fintype.card Pairs + 1), C (coeffK j) * X ^ j
      have hgt_map : gt.map (algebraMap K (AlgebraicClosure K)) =
          U.map (MvPolynomial.aeval α).toRingHom := by
        ext j
        rw [coeff_map, coeff_map]
        have hsum_coeff : gt.coeff j = ∑ r ∈ Finset.range (Fintype.card Pairs + 1),
            (C (coeffK r) * X ^ r).coeff j := map_sum (Polynomial.lcoeff K j) _ _
        rw [hsum_coeff]
        simp only [coeff_C_mul_X_pow]
        by_cases hj : j ≤ Fintype.card Pairs
        · rw [Finset.sum_ite_eq _ _ _, if_pos (Finset.mem_range.mpr (by omega))]
          exact (hcoeffK_eq j).symm
        · rw [Finset.sum_ite_eq _ _ _, if_neg (by simp; omega), map_zero]
          have : U.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          rw [this, map_zero]
      have hgt_mon : gt.Monic := by
        have hm' : (gt.map (algebraMap K (AlgebraicClosure K))).Monic := by
          rw [hgt_map]; exact hU_mon.map _
        rw [Polynomial.Monic]
        apply (algebraMap K (AlgebraicClosure K)).injective
        rw [map_one, ← leadingCoeff_map_of_injective (algebraMap K _).injective]
        exact hm'.leadingCoeff
      have hgt_deg : gt.natDegree = 2 ^ k * (m * (n - 1)) := by
        rw [← hcard_pairs, ← hU_deg,
          ← natDegree_map_eq_of_injective (algebraMap K (AlgebraicClosure K)).injective,
          hgt_map, hU_mon.natDegree_map]
      obtain ⟨z, hzI, hzg⟩ := ih (m * (n - 1)) hodd_prod gt hgt_mon hgt_deg
      have hzU : (U.map (MvPolynomial.aeval α).toRingHom).eval z = 0 := by
        rw [← hgt_map, eval_map, ← aeval_def]
        exact hzg
      simp only [U, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
        eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff] at hzU
      obtain ⟨p, _, hp0⟩ := hzU
      have hzeq : z = α p.1.1 + α p.1.2 + algebraMap K (AlgebraicClosure K) t * α p.1.1 * α p.1.2 := by
        have hp0' : z - (MvPolynomial.aeval α) ((MvPolynomial.X p.1.1 + MvPolynomial.X p.1.2 +
            MvPolynomial.C t * MvPolynomial.X p.1.1 * MvPolynomial.X p.1.2 : MvPolynomial (Fin n) K)) = 0 := hp0
        rw [map_add, map_add, map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
          MvPolynomial.aeval_C] at hp0'
        exact sub_eq_zero.mp hp0'
      exact ⟨p, hzeq ▸ hzI⟩
    choose pairOf hpairOf using hpair_of_t
    haveI : CharZero K := charZero_of_isRealClosed
    haveI : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
    obtain ⟨t₁, t₂, hne, hpeq⟩ := Finite.exists_ne_map_eq_of_infinite pairOf
    let p := pairOf t₁
    have h1 : α p.1.1 + α p.1.2 + algebraMap K _ t₁ * α p.1.1 * α p.1.2 ∈ K⟮I⟯ := hpairOf t₁
    have h2 : α p.1.1 + α p.1.2 + algebraMap K _ t₂ * α p.1.1 * α p.1.2 ∈ K⟮I⟯ := by
      have ht2 := hpairOf t₂
      rw [← hpeq] at ht2
      exact ht2
    have hdiff_ne : algebraMap K (AlgebraicClosure K) (t₁ - t₂) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K _).injective).mpr (sub_ne_zero.mpr hne)
    have hprod_mem : α p.1.1 * α p.1.2 ∈ K⟮I⟯ := by
      have hsub : (α p.1.1 + α p.1.2 + algebraMap K _ t₁ * α p.1.1 * α p.1.2) -
          (α p.1.1 + α p.1.2 + algebraMap K _ t₂ * α p.1.1 * α p.1.2) =
          algebraMap K _ (t₁ - t₂) * (α p.1.1 * α p.1.2) := by
        rw [map_sub]; ring
      have heq : α p.1.1 * α p.1.2 =
          ((α p.1.1 + α p.1.2 + algebraMap K _ t₁ * α p.1.1 * α p.1.2) -
            (α p.1.1 + α p.1.2 + algebraMap K _ t₂ * α p.1.1 * α p.1.2)) /
          algebraMap K _ (t₁ - t₂) := by
        rw [hsub, mul_div_cancel_left₀ _ hdiff_ne]
      rw [heq]
      exact K⟮I⟯.div_mem (K⟮I⟯.sub_mem h1 h2) (K⟮I⟯.algebraMap_mem (t₁ - t₂))
    have hsum_mem : α p.1.1 + α p.1.2 ∈ K⟮I⟯ := by
      have heq : α p.1.1 + α p.1.2 =
          (α p.1.1 + α p.1.2 + algebraMap K _ t₁ * α p.1.1 * α p.1.2) -
            algebraMap K _ t₁ * (α p.1.1 * α p.1.2) := by ring
      rw [heq]
      exact K⟮I⟯.sub_mem h1 (K⟮I⟯.mul_mem (K⟮I⟯.algebraMap_mem t₁) hprod_mem)
    have hα_mem : α p.1.1 ∈ K⟮I⟯ := mem_adjoin_I_of_sum_mul hI hsum_mem hprod_mem
    refine ⟨α p.1.1, hα_mem, ?_⟩
    rw [aeval_def, ← eval_map]
    change fE.eval (α p.1.1) = 0
    rw [hsplit, eval_prod, Finset.prod_eq_zero_iff]
    exact ⟨p.1.1, Finset.mem_univ _, by simp⟩

/-- **Real Factorization Lemma:** Every nonconstant polynomial `f : K[X]` over a real closed
field `K` is divisible either by a linear factor `X - C r` or by a strictly positive quadratic
factor `(X - C u)^2 + C (v^2)` with `v ≠ 0`. -/
lemma exists_linear_or_pos_quad_factor {f : K[X]} (hf : 0 < f.natDegree) :
    (∃ r : K, (X - C r) ∣ f) ∨
    (∃ u v : K, v ≠ 0 ∧ ((X - C u) ^ 2 + C (v ^ 2)) ∣ f) := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  -- Pick `I : AlgebraicClosure K` with `I² = -1`
  let pI : (AlgebraicClosure K)[X] := X ^ 2 + 1
  have hpI_deg : pI.degree ≠ 0 := by
    have hnd : pI.natDegree = 2 := by simp [pI, natDegree_add_eq_left_of_natDegree_lt]
    rw [degree_eq_natDegree (by intro h; simp [h] at hnd), hnd]; decide
  obtain ⟨I, hIroot⟩ := IsAlgClosed.exists_root pI hpI_deg
  have hI : I * I = -1 := by
    simp only [pI, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] at hIroot
    linear_combination hIroot
  have hI_not_K : ∀ a : K, I ≠ algebraMap K (AlgebraicClosure K) a := by
    intro a heq
    have hsq : IsSquare (-1 : K) := ⟨a, by
      apply (algebraMap K (AlgebraicClosure K)).injective
      rw [map_neg, map_one, map_mul, ← heq, hI]⟩
    haveI : IsFormallyReal K := isFormallyReal_K
    rcases hsq with ⟨w, hw⟩
    have hsum : (1 : K) * 1 + w * w = 0 := by linear_combination -hw
    exact one_ne_zero (mul_self_eq_zero.mp
      (IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self 1) (IsSumSq.mul_self w) hsum))
  -- Factor `f.natDegree = 2^k * m` with `m` odd
  let k := f.natDegree.factorization 2
  let m := f.natDegree / 2 ^ k
  have hkm : f.natDegree = 2 ^ k * m :=
    (Nat.mul_div_cancel' (Nat.ordProj_dvd f.natDegree 2)).symm
  have hm_odd : Odd m := by
    rw [Nat.odd_iff]
    by_contra heven
    have hdvd2 : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by omega)
    have hne0 : f.natDegree ≠ 0 := hf.ne'
    have h2 : 2 ^ (k + 1) ∣ f.natDegree := by
      rcases hdvd2 with ⟨q, hq⟩
      exact ⟨q, by rw [hkm, hq, pow_succ]; ring⟩
    have hle : k + 1 ≤ f.natDegree.factorization 2 :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp h2
    omega
  let fm : K[X] := C f.leadingCoeff⁻¹ * f
  have hfm_mon : fm.Monic :=
    monic_C_mul_of_mul_leadingCoeff_eq_one (inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hf0))
  have hfm_deg : fm.natDegree = 2 ^ k * m := by
    rw [natDegree_C_mul (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0)), hkm]
  obtain ⟨z, hzI, hzf⟩ := laplace_exists_root_in_adjoin_I hI k m hm_odd fm hfm_mon hfm_deg
  have hzf0 : aeval z f = 0 := by
    rw [map_mul, aeval_C] at hzf
    have hne : algebraMap K (AlgebraicClosure K) f.leadingCoeff⁻¹ ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap K _).injective).mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hf0))
    exact (mul_eq_zero.mp hzf).resolve_left hne
  obtain ⟨u, v, rfl⟩ := (mem_adjoin_I_iff hI z).mp hzI
  by_cases hv : v = 0
  · left
    refine ⟨u, dvd_iff_isRoot.mpr ?_⟩
    apply (algebraMap K (AlgebraicClosure K)).injective
    have h1 : algebraMap K (AlgebraicClosure K) (f.eval u) =
        aeval (algebraMap K (AlgebraicClosure K) u) f := by
      rw [aeval_algebraMap_apply]
      rfl
    rw [h1, map_zero]
    simpa [hv] using hzf0
  · right
    refine ⟨u, v, hv, ?_⟩
    let q : K[X] := (X - C u) ^ 2 + C (v ^ 2)
    have hq_root : aeval (algebraMap K _ u + algebraMap K _ v * I) q = 0 := by
      simp only [q, map_add, map_pow, map_sub, aeval_X, aeval_C]
      linear_combination (algebraMap K (AlgebraicClosure K) v) ^ 2 * hI
    have hq_deg : q.natDegree = 2 := by
      have : q = X ^ 2 + C (-2 * u) * X + C (u ^ 2 + v ^ 2) := by
        simp only [q, map_add, map_mul, map_neg, map_ofNat, map_pow]; ring
      rw [this]
      compute_degree!
    have hrem_deg : (f % q).natDegree < 2 := by
      by_cases hr0 : f % q = 0
      · rw [hr0, natDegree_zero]; norm_num
      · have hq0 : q ≠ 0 := by intro h; simp [h] at hq_deg
        rw [← hq_deg]
        exact natDegree_lt_natDegree hr0 (degree_mod_lt f hq0)
    have hrem_eval : aeval (algebraMap K _ u + algebraMap K _ v * I) (f % q) = 0 := by
      have hdiv : q * (f / q) + f % q = f := EuclideanDomain.div_add_mod f q
      have := congrArg (aeval (algebraMap K _ u + algebraMap K _ v * I)) hdiv
      rw [map_add, map_mul, hq_root, zero_mul, zero_add, hzf0] at this
      exact this
    have hrem0 : f % q = 0 := by
      have hlin := eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp hrem_deg)
      rw [hlin] at hrem_eval
      simp only [map_add, map_mul, aeval_C, aeval_X] at hrem_eval
      have hc1 : (f % q).coeff 1 = 0 := by
        by_contra hc1
        apply hI_not_K (-((f % q).coeff 0 + (f % q).coeff 1 * u) / ((f % q).coeff 1 * v))
        have hden : algebraMap K (AlgebraicClosure K) ((f % q).coeff 1) *
            algebraMap K (AlgebraicClosure K) v ≠ 0 := by
          rw [← map_mul]
          exact (map_ne_zero_iff _ (algebraMap K _).injective).mpr (mul_ne_zero hc1 hv)
        simp only [map_div₀, map_neg, map_add, map_mul]
        rw [eq_div_iff hden]
        linear_combination hrem_eval
      have hc0 : (f % q).coeff 0 = 0 := by
        have h0 : algebraMap K (AlgebraicClosure K) ((f % q).coeff 0) = 0 := by
          simpa [hc1] using hrem_eval
        exact (algebraMap K (AlgebraicClosure K)).injective (h0.trans (map_zero _).symm)
      rw [hlin, hc1, hc0]
      simp
    exact ⟨f / q, by have := EuclideanDomain.div_add_mod f q; rw [hrem0, add_zero] at this; exact this.symm⟩

end LaplaceFTA

/-! ## Polynomial IVT, Rolle's Theorem, and Monotonicity over Any `IsRealClosed` Field -/

section IVTAndRolle

variable {K : Type*} [Field K] [IsRealClosed K]

/-- **Polynomial Intermediate Value Theorem** over any real closed field `K` (with its
canonical linear order `realClosedLinearOrder K`). -/
theorem exists_isRoot_of_sign_change (f : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    a < b → f.eval a * f.eval b < 0 → ∃ c : K, a < c ∧ c < b ∧ f.eval c = 0 := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro hab hsign
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    by_cases hd0 : d = 0
    · rw [hd0] at hdeg
      rw [eq_C_of_natDegree_eq_zero hdeg, eval_C, eval_C] at hsign
      exact absurd hsign (not_lt_of_ge (mul_self_nonneg (f.coeff 0)))
    · have hf_pos : 0 < f.natDegree := by omega
      rcases exists_linear_or_pos_quad_factor hf_pos with ⟨r, g, rfl⟩ | ⟨u, v, hv, g, rfl⟩
      · have hg0 : g ≠ 0 := by
          intro h; simp [h] at hsign
        have hlt : g.natDegree < d := by
          rw [← hdeg, natDegree_mul (X_sub_C_ne_zero r) hg0, natDegree_X_sub_C]
          omega
        by_cases hr : a < r ∧ r < b
        · exact ⟨r, hr.1, hr.2, by simp⟩
        · have har : a - r ≠ 0 := by
            intro h0; simp [sub_eq_zero.mp h0] at hsign
          have hbr : b - r ≠ 0 := by
            intro h0; simp [sub_eq_zero.mp h0] at hsign
          have hpos_ab : 0 < (a - r) * (b - r) := by
            rcases lt_or_gt_of_ne (sub_ne_zero.mp har) with ha | ha
            · have hb : b < r := by
                rcases lt_or_gt_of_ne (sub_ne_zero.mp hbr) with h | h
                · exact h
                · exact False.elim (hr ⟨ha, h⟩)
              exact mul_pos_of_neg_of_neg (sub_neg.mpr ha) (sub_neg.mpr hb)
            · have hb : r < b := lt_trans ha hab
              exact mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb)
          have hg_sign : g.eval a * g.eval b < 0 := by
            simp only [eval_mul, eval_sub, eval_X, eval_C] at hsign
            have hrearr : (a - r) * g.eval a * ((b - r) * g.eval b) =
                ((a - r) * (b - r)) * (g.eval a * g.eval b) := by ring
            rw [hrearr] at hsign
            exact (mul_neg_iff.mp hsign).resolve_right (fun h => not_lt_of_gt hpos_ab h.1) |>.2
          obtain ⟨c, hac, hcb, hgc⟩ := ih g.natDegree hlt g hg_sign rfl
          exact ⟨c, hac, hcb, by simp [hgc]⟩
      · have hg0 : g ≠ 0 := by intro h; simp [h] at hsign
        let q : K[X] := (X - C u) ^ 2 + C (v ^ 2)
        have hq_pos : ∀ x : K, 0 < q.eval x := fun x => by
          simp only [q, eval_add, eval_pow, eval_sub, eval_X, eval_C]
          exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
        have hq_deg : q.natDegree = 2 := by
          have : q = X ^ 2 + C (-2 * u) * X + C (u ^ 2 + v ^ 2) := by
            simp only [q, map_add, map_mul, map_neg, map_ofNat, map_pow]; ring
          rw [this]; compute_degree!
        have hq0 : q ≠ 0 := by intro h; simp [h] at hq_deg
        have hlt : g.natDegree < d := by
          rw [← hdeg, natDegree_mul hq0 hg0, hq_deg]; omega
        have hg_sign : g.eval a * g.eval b < 0 := by
          simp only [eval_mul] at hsign
          have hrearr : q.eval a * g.eval a * (q.eval b * g.eval b) =
              (q.eval a * q.eval b) * (g.eval a * g.eval b) := by ring
          rw [hrearr] at hsign
          have hpos_q : 0 < q.eval a * q.eval b := mul_pos (hq_pos a) (hq_pos b)
          exact (mul_neg_iff.mp hsign).resolve_right (fun h => not_lt_of_gt hpos_q h.1) |>.2
        obtain ⟨c, hac, hcb, hgc⟩ := ih g.natDegree hlt g hg_sign rfl
        exact ⟨c, hac, hcb, by simp [hgc]⟩

/-- Factor out the exact multiplicity of a root `a` of a nonzero polynomial `f`. -/
private lemma factor_root_mult {f : K[X]} (hf : f ≠ 0) {a : K} (ha : f.eval a = 0) :
    ∃ (m : ℕ) (g : K[X]), 0 < m ∧ g.eval a ≠ 0 ∧ f = (X - C a) ^ m * g := by
  induction hdeg : f.natDegree using Nat.strong_induction_on generalizing f with
  | ind d ih =>
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr ha
    have hq0 : q ≠ 0 := fun h => hf (by simp [hq, h])
    have hq_lt : q.natDegree < d := by
      rw [← hdeg, hq, natDegree_mul (X_sub_C_ne_zero a) hq0, natDegree_X_sub_C]; omega
    by_cases hqa : q.eval a = 0
    · obtain ⟨m, g, hm, hga, hqg⟩ := ih q.natDegree hq_lt hq0 hqa rfl
      refine ⟨m + 1, g, Nat.succ_pos m, hga, ?_⟩
      rw [hq, hqg, pow_succ', mul_assoc]
    · exact ⟨1, q, Nat.one_pos, hqa, by rw [pow_one]; exact hq⟩

/-- **Polynomial Rolle's Theorem** over any real closed field `K`: if `a < b` and
`f.eval a = f.eval b`, then `derivative f` has a root in `(a, b)`. -/
theorem exists_deriv_isRoot_of_eq (f : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    a < b → f.eval a = f.eval b → ∃ c : K, a < c ∧ c < b ∧ (derivative f).eval c = 0 := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  haveI : CharZero K := charZero_of_isRealClosed
  intro hab heq
  -- Reduce to `f.eval a = 0` and `f.eval b = 0` by subtracting `C (f.eval a)`
  let p : K[X] := f - C (f.eval a)
  have hp_deriv : derivative p = derivative f := by simp [p]
  rw [← hp_deriv]
  have hpa : p.eval a = 0 := by simp [p]
  have hpb : p.eval b = 0 := by simp [p, heq]
  by_cases hp0 : p = 0
  · refine ⟨(a + b) / 2, ?_, ?_, by simp [hp0]⟩
    · linarith
    · linarith
  · -- Pick the smallest root `b'` of `p` in `(a, b]`
    let S : Finset K := p.roots.toFinset.filter (fun r => a < r ∧ r ≤ b)
    have hbS : b ∈ S := by
      simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
      exact ⟨hpb, hab, le_refl b⟩
    let b' : K := S.min' ⟨b, hbS⟩
    have hb'S : b' ∈ S := Finset.min'_mem S ⟨b, hbS⟩
    have hb'a : a < b' := (Finset.mem_filter.mp hb'S).2.1
    have hb'b : b' ≤ b := (Finset.mem_filter.mp hb'S).2.2
    have hpb' : p.eval b' = 0 := by
      have := (Finset.mem_filter.mp hb'S).1
      rw [Multiset.mem_toFinset, mem_roots hp0] at this
      exact this
    have hno_root : ∀ x : K, a < x → x < b' → p.eval x ≠ 0 := by
      intro x hax hxb' hx0
      have hxS : x ∈ S := by
        simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
        exact ⟨hx0, hax, le_trans hxb'.le hb'b⟩
      exact not_lt_of_ge (Finset.min'_le S x hxS) hxb'
    obtain ⟨m, p₁, hm, hp₁a, hp_eq1⟩ := factor_root_mult hp0 hpa
    have hp₁0 : p₁ ≠ 0 := fun h => hp0 (by simp [hp_eq1, h])
    have hp₁b' : p₁.eval b' = 0 := by
      have h0 : ((X - C a) ^ m * p₁).eval b' = 0 := hp_eq1 ▸ hpb'
      simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hb'a.ne'))
    obtain ⟨n, g, hn, hgb', hp₁_eq⟩ := factor_root_mult hp₁0 hp₁b'
    have hp_fac : p = (X - C a) ^ m * (X - C b') ^ n * g := by
      rw [hp_eq1, hp₁_eq, mul_assoc]
    have hga : g.eval a ≠ 0 := by
      intro h0
      apply hp₁a
      rw [hp₁_eq, eval_mul, h0, mul_zero]
    -- `g` has no root in `(a, b')`, so `g.eval a * g.eval b' > 0` by IVT
    have hg_same_sign : 0 < g.eval a * g.eval b' := by
      rcases lt_trichotomy (g.eval a * g.eval b') 0 with hneg | hzero | hpos
      · obtain ⟨c, hac, hcb', hgc⟩ := exists_isRoot_of_sign_change g hb'a hneg
        exact False.elim (hno_root c hac hcb' (by rw [hp_fac, eval_mul, hgc, mul_zero]))
      · exact False.elim (mul_ne_zero hga hgb' hzero)
      · exact hpos
    -- Differentiate `p = (X - C a)^m * (X - C b')^n * g`
    let h : K[X] :=
      C (m : K) * (X - C b') * g + C (n : K) * (X - C a) * g +
        (X - C a) * (X - C b') * derivative g
    have hderiv : derivative p = (X - C a) ^ (m - 1) * (X - C b') ^ (n - 1) * h := by
      rw [hp_fac, derivative_mul, derivative_mul, derivative_pow, derivative_pow,
        derivative_X_sub_C, derivative_X_sub_C, mul_one, mul_one]
      have hm1 : (X - C a) ^ m = (X - C a) ^ (m - 1) * (X - C a) := by
        rw [← pow_succ, Nat.sub_add_cancel hm]
      have hn1 : (X - C b') ^ n = (X - C b') ^ (n - 1) * (X - C b') := by
        rw [← pow_succ, Nat.sub_add_cancel hn]
      simp only [h]
      linear_combination
        (derivative g * (X - C b') ^ n) * hm1 +
        ((X - C a) ^ (m - 1) * (X - C a) * derivative g) * hn1 +
        ((C (m : K) * (X - C a) ^ (m - 1)) * g) * hn1 +
        (C (n : K) * (X - C b') ^ (n - 1) * g) * hm1
    have hha : h.eval a = (m : K) * (a - b') * g.eval a := by
      simp [h]
    have hhb' : h.eval b' = (n : K) * (b' - a) * g.eval b' := by
      simp [h]
    have hh_sign : h.eval a * h.eval b' < 0 := by
      rw [hha, hhb']
      have hm_pos : (0 : K) < (m : K) := Nat.cast_pos.mpr hm
      have hn_pos : (0 : K) < (n : K) := Nat.cast_pos.mpr hn
      have hsub_pos : 0 < b' - a := sub_pos.mpr hb'a
      have hrearr : (m : K) * (a - b') * g.eval a * ((n : K) * (b' - a) * g.eval b') =
          -((m : K) * (n : K) * (b' - a) * (b' - a) * (g.eval a * g.eval b')) := by ring
      rw [hrearr]
      exact neg_lt_zero.mpr (by positivity)
    obtain ⟨c, hac, hcb', hhc⟩ := exists_isRoot_of_sign_change h hb'a hh_sign
    exact ⟨c, hac, lt_of_lt_of_le hcb' hb'b, by rw [hderiv, eval_mul, hhc, mul_zero]⟩

/-- If `derivative f` has no root on `(a, b)`, then `f` cannot take the same value at two
distinct points of `[a, b]`, and in particular has at most one root in `[a, b]`. -/
theorem eval_ne_of_deriv_ne_zero (f : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    (∀ x : K, a < x → x < b → (derivative f).eval x ≠ 0) →
    ∀ u v : K, a ≤ u → u < v → v ≤ b → f.eval u ≠ f.eval v := by
  letI : LinearOrder K := realClosedLinearOrder K
  intro hderiv u v hau huv hvb heq
  obtain ⟨c, huc, hcv, hc0⟩ := exists_deriv_isRoot_of_eq f huv heq
  exact hderiv c (lt_of_le_of_lt hau huc) (lt_of_lt_of_le hcv hvb) hc0

/-- **Polynomial Mean Value Sign Lemma:** If `derivative f` has constant positive sign on
`(a, b)`, then `f` is strictly increasing on `[a, b]`; if negative, strictly decreasing. -/
theorem eval_lt_of_deriv_pos (f : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    (∀ x : K, a < x → x < b → 0 < (derivative f).eval x) →
    ∀ u v : K, a ≤ u → u < v → v ≤ b → f.eval u < f.eval v := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro hpos u v hau huv hvb
  by_contra! hle
  -- Apply Rolle to `g(X) = C (v - u) * f - C (f.eval v - f.eval u) * X`
  let g : K[X] := C (v - u) * f - C (f.eval v - f.eval u) * X
  have hgeq : g.eval u = g.eval v := by
    simp only [g, eval_sub, eval_mul, eval_C, eval_X]
    ring
  obtain ⟨c, huc, hcv, hc0⟩ := exists_deriv_isRoot_of_eq g huv hgeq
  have hdg : (derivative g).eval c = (v - u) * (derivative f).eval c - (f.eval v - f.eval u) := by
    simp [g, derivative_sub, derivative_C_mul]
  rw [hdg] at hc0
  have h1 : 0 < (v - u) * (derivative f).eval c :=
    mul_pos (sub_pos.mpr huv) (hpos c (lt_of_le_of_lt hau huc) (lt_of_lt_of_le hcv hvb))
  have h2 : f.eval v - f.eval u ≤ 0 := sub_nonpos.mpr hle
  linarith

theorem eval_gt_of_deriv_neg (f : K[X]) {a b : K} :
    letI : LinearOrder K := realClosedLinearOrder K
    (∀ x : K, a < x → x < b → (derivative f).eval x < 0) →
    ∀ u v : K, a ≤ u → u < v → v ≤ b → f.eval v < f.eval u := by
  letI : LinearOrder K := realClosedLinearOrder K
  haveI : IsStrictOrderedRing K := realClosed_isStrictOrderedRing K
  intro hneg u v hau huv hvb
  have hpos : ∀ x : K, a < x → x < b → 0 < (derivative (-f)).eval x := by
    intro x hax hxb
    rw [derivative_neg, eval_neg]
    exact neg_pos.mpr (hneg x hax hxb)
  have h := eval_lt_of_deriv_pos (-f) hpos u v hau huv hvb
  simp only [eval_neg, neg_lt_neg_iff] at h
  exact h

end IVTAndRolle

end
end CRNT.RatioClosure.RealClosed
