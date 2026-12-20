import CRNT.Persistence.ZeroSeparatingRegion
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Compact polyhedral trapping region in arbitrary dimension

`exists_compact_wr_region` combines the polynomial-scale zero-separating region (`exists_zsh_poly`)
with a dual nested-envelope barrier at infinity (`level_validity_min`) to produce a **compact**
polyhedron `P = {x | ∀ i, b i ≤ ⟨a i, x⟩} ⊆ [η, M]ⁿ` (`0 < η ≤ M`) in arbitrary dimension `n ≥ 1`
containing any given positive initial point `x₀`, such that on every active facet of the enlarged
band `P_σ` (`σ ∈ [0, R']`), every `h ∈ H` with `⟨a i, h⟩ < 0` satisfies `δ ≤ ∑ h_q log x_q`.

Unlike `exists_zsh`, no a priori upper bound `M` is required.  The lower barrier at scale
`ε₁ = Λ ^ (-C₁)` keeps every coordinate above `(1/2) Λ ^ (-C₁ · eexp H 0)` inside the box
`x ≤ 2Λ`, so on any active infinity facet the rescaled coordinates `w_q = Λ⁻² x_q` satisfy the
fixed box ratio `w₀^B ≤ w_{n-1}` (`B = C₁ · eexp H 0 + 5`) needed by `level_validity_min`.

Nothing here is an axiom or a `sorry`.
-/

namespace CRNT
namespace Persistence

open Finset BTree Real Filter Topology

variable {n : ℕ}

/-- The vector transform mapping `h : Fin n → ℝ` to the `ℕ → ℝ` vector used in `level_validity_min`
for the infinity barrier: `h̃ 0 = -extZ h 0 - 2 ∑_{l < n-1} extZ h (l+1)` and
`h̃ (l+1) = extZ h (l+1)`. -/
noncomputable def infTransform (h : Fin n → ℝ) : ℕ → ℝ
  | 0 => -extZ h 0 - 2 * ∑ l ∈ range (n - 1), extZ h (l + 1)
  | l + 1 => extZ h (l + 1)

/-- The inward normal of the infinity facet for a path `P` of a depth-`(n-1)` blueprint tree. -/
noncomputable def infNormal (t : BTree (n - 1)) (P : List ℕ) : Fin n → ℝ :=
  fun q => if q.val = 0 then -1 else leafB t 0 (fun _ => 1) P (q.val - 1) - 2

/-- The inward offset of the infinity facet at scale `Λ > 0`. -/
noncomputable def infOffset (t : BTree (n - 1)) (Λ : ℝ) (P : List ℕ) : ℝ :=
  -Λ - Λ ^ 2 * pathD Λ⁻¹ t P

/-- Along any path of a well-formed blueprint tree with basepoint `1`, every leaf coordinate is at
least `1`. -/
theorem leafB_ge_one {m : ℕ} (t : BTree m) (ρ0 : ℝ) (hWF : WF t 1 ρ0) (P : List ℕ)
    (hP : IsPath t P) : ∀ l, l < m → 1 ≤ leafB t 0 (fun _ => 1) P l := by
  have hmono := leafB_mono t 0 (fun _ => 1) 1 ρ0 hWF P hP
  intro l hl
  induction l with
  | zero => exact hmono.1 (by omega)
  | succ l ih => exact le_trans (ih (by omega)) (hmono.2 l (by omega) (by omega))

/-- Every infinity inward normal is monotone. -/
theorem infNormal_monotone {t : BTree (n - 1)} {ρ0 : ℝ} (hWF : WF t 1 ρ0) {P : List ℕ}
    (hP : IsPath t P) : Monotone (infNormal t P) := by
  have hmono := leafB_mono t 0 (fun _ => 1) 1 ρ0 hWF P hP
  have hge1 := leafB_ge_one t ρ0 hWF P hP
  have hle : ∀ l l', l ≤ l' → l' < n - 1 →
      leafB t 0 (fun _ => 1) P l ≤ leafB t 0 (fun _ => 1) P l' := by
    intro l l' hll' hl'
    induction l', hll' using Nat.le_induction with
    | base => exact le_rfl
    | succ l' _ ih => exact le_trans (ih (by omega)) (hmono.2 l' (by omega) (by omega))
  intro q q' hqq'
  have hqq'' : q.val ≤ q'.val := hqq'
  have hq' := q'.isLt
  simp only [infNormal]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · linarith [hge1 (q'.val - 1) (by omega)]
  · exfalso; omega
  · linarith [hle (q.val - 1) (q'.val - 1) (by omega) (by omega)]

/-- On the wall path, `leafB` is identically `βp`. -/
theorem leafB_wallPath : ∀ {d : ℕ} (t : BTree d) (βp ρp : ℝ) (j : ℕ) (b : ℕ → ℝ),
    WF t βp ρp → ∀ l, j ≤ l → l < j + d → leafB t j b (wallPath t) l = βp
  | _, .leaf, _, _, _, _, _, _, h1, h2 => by omega
  | d + 1, .node _ β _ hi sub, βp, ρp, j, b, hWF, l, h1, h2 => by
      simp only [wallPath, leafB]
      rcases eq_or_lt_of_le h1 with rfl | hlt
      · rw [leafB_apply_lt (sub 0) (j + 1) _ _ j (by omega), Function.update_self, hWF.2.1]
      · have ih := leafB_wallPath (sub 0) (β 0) (nodeRad ρp _ β hi 0) (j + 1)
          (Function.update b j (β 0)) (hWF.2.2.2.2 0 hWF.1) l (by omega) (by omega)
        rw [ih, hWF.2.1]

/-- On the wall path, `pathD` is `0`. -/
theorem pathD_wallPath (ε : ℝ) : ∀ {d : ℕ} (t : BTree d), pathD ε t (wallPath t) = 0
  | _, .leaf => rfl
  | _ + 1, .node _ _ _ _ sub => by
      simp only [wallPath, pathD, colD_zero, zero_add]
      exact pathD_wallPath ε (sub 0)

/-- On the wall path, `infNormal` is identically `-1`. -/
theorem infNormal_wallPath {t : BTree (n - 1)} {ρ0 : ℝ} (hWF : WF t 1 ρ0) (q : Fin n) :
    infNormal t (wallPath t) q = -1 := by
  simp only [infNormal]
  split_ifs with h0
  · rfl
  · have hq := q.isLt
    have h1 := leafB_wallPath t 1 ρ0 0 (fun _ => 1) hWF (q.val - 1) (by omega) (by omega)
    linarith

/-- Splitting a `Fin n` sum into index `0` and `range (n - 1)` via `extZ`. -/
theorem sum_fin_split (hn : 1 ≤ n) (f : Fin n → ℝ) :
    ∑ q : Fin n, f q = extZ f 0 + ∑ l ∈ range (n - 1), extZ f (l + 1) := by
  rw [sum_fin_eq_range, show range n = range ((n - 1) + 1) from by congr 1; omega,
    sum_range_succ', add_comm]

/-- `extZ` of a product is the product of `extZ` values. -/
theorem extZ_mul (f g : Fin n → ℝ) (i : ℕ) :
    extZ (fun q => f q * g q) i = extZ f i * extZ g i := by
  unfold extZ; split_ifs <;> ring

/-- The inward infinity dot product equals `normalDot` on `infTransform`. -/
theorem fdot_infNormal_eq_normalDot (hn : 1 ≤ n) (t : BTree (n - 1)) (P : List ℕ)
    (h : Fin n → ℝ) :
    fdot (infNormal t P) h = normalDot (n - 1) t P (infTransform h) := by
  unfold fdot normalDot
  rw [sum_fin_split hn]
  have h0 : extZ (fun q => infNormal t P q * h q) 0 = -extZ h 0 := by
    simp only [extZ, show 0 < n by omega, ↓reduceDIte, infNormal, ↓reduceIte]; ring
  have hrest : ∑ l ∈ range (n - 1), extZ (fun q => infNormal t P q * h q) (l + 1) =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ h (l + 1) -
      2 * ∑ l ∈ range (n - 1), extZ h (l + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [extZ, hl', ↓reduceDIte, infNormal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]
    ring
  rw [h0, hrest]
  simp only [infTransform]
  ring

/-- Relation between `fdot (infNormal t P) y` and `BTree.val Λ⁻¹ t P w`. -/
theorem fdot_infNormal_add_pathD (hn : 1 ≤ n) (t : BTree (n - 1)) (Λ : ℝ) (hΛ : Λ ≠ 0)
    (P : List ℕ) (hP : IsPath t P) (y : Fin n → ℝ) (w : ℕ → ℝ)
    (hw : ∀ l, l < n - 1 → w l = Λ⁻¹ ^ 2 * extZ y (l + 1)) :
    fdot (infNormal t P) y + Λ ^ 2 * pathD Λ⁻¹ t P =
      -extZ y 0 - 2 * ∑ l ∈ range (n - 1), extZ y (l + 1) +
      Λ ^ 2 * BTree.val Λ⁻¹ t P w := by
  rw [val_eq Λ⁻¹ t 0 (fun _ => 1) P hP]
  unfold fdot
  rw [sum_fin_split hn]
  have h0 : extZ (fun q => infNormal t P q * y q) 0 = -extZ y 0 := by
    simp only [extZ, show 0 < n by omega, ↓reduceDIte, infNormal, ↓reduceIte]; ring
  have hrest : ∑ l ∈ range (n - 1), extZ (fun q => infNormal t P q * y q) (l + 1) =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ y (l + 1) -
      2 * ∑ l ∈ range (n - 1), extZ y (l + 1) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [extZ, hl', ↓reduceDIte, infNormal, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, add_tsub_cancel_right]
    ring
  have hsum : Λ ^ 2 * ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P (0 + l) * w l =
      ∑ l ∈ range (n - 1), leafB t 0 (fun _ => 1) P l * extZ y (l + 1) := by
    rw [mul_sum]
    refine sum_congr rfl fun l hl => ?_
    rw [zero_add, hw l (mem_range.mp hl)]
    have hinv : Λ ^ 2 * Λ⁻¹ ^ 2 = 1 := by field_simp
    calc Λ ^ 2 * (leafB t 0 (fun _ => 1) P l * (Λ⁻¹ ^ 2 * extZ y (l + 1)))
        = (Λ ^ 2 * Λ⁻¹ ^ 2) * (leafB t 0 (fun _ => 1) P l * extZ y (l + 1)) := by ring
      _ = leafB t 0 (fun _ => 1) P l * extZ y (l + 1) := by rw [hinv, one_mul]
  rw [h0, hrest, mul_add, hsum]
  ring

/-- Exact logarithmic identity connecting `infTransform h` evaluated on `w_i = Λ⁻² y_i` to `h`
evaluated on `y_i`. -/
theorem sum_infTransform_log (hn : 1 ≤ n) (Λ : ℝ) (hΛ : 0 < Λ) (h y : Fin n → ℝ)
    (hy : ∀ q, 0 < y q) :
    ∑ i ∈ range ((n - 1) + 1),
      infTransform h i * log (if hi : i < n then Λ⁻¹ ^ 2 * y ⟨i, hi⟩ else 1) =
    ∑ q : Fin n, h q * log (y q) +
      2 * (∑ q : Fin n, h q) * (log Λ - log (y ⟨0, hn⟩)) := by
  rw [sum_range_succ', sum_fin_split hn (fun q => h q * log (y q)), sum_fin_split hn h]
  have hlog : ∀ q : Fin n, log (Λ⁻¹ ^ 2 * y q) = log (y q) - 2 * log Λ := by
    intro q
    rw [log_mul (by positivity) (hy q).ne', log_pow, log_inv]
    ring
  have h0_eq : extZ (fun q => h q * log (y q)) 0 = extZ h 0 * log (y ⟨0, hn⟩) := by
    simp [extZ, show 0 < n by omega]
  have hrest_log : ∑ l ∈ range (n - 1),
      infTransform h (l + 1) * log (if hi : l + 1 < n then Λ⁻¹ ^ 2 * y ⟨l + 1, hi⟩ else 1) =
      ∑ l ∈ range (n - 1), extZ (fun q => h q * log (y q)) (l + 1) -
      2 * (∑ l ∈ range (n - 1), extZ h (l + 1)) * log Λ := by
    rw [mul_sum, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun l hl => ?_
    have hl' : l + 1 < n := by have := mem_range.mp hl; omega
    simp only [infTransform, extZ, hl', ↓reduceDIte, hlog]
    ring
  rw [hrest_log, h0_eq]
  simp only [infTransform, show 0 < n by omega, ↓reduceDIte, hlog]
  ring

/-- Derivative of `Λ ↦ Λ^2 * colD Λ⁻¹ β hi i` on `(0, ∞)`. -/
private theorem colD_inv_mul_sq_hasDerivAt (β hi : ℕ → ℝ) (i : ℕ) {Λ : ℝ} (hΛ : 0 < Λ) :
    HasDerivAt (fun x : ℝ => x ^ 2 * colD x⁻¹ β hi i)
      (-∑ i' ∈ range i, (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i')) Λ := by
  have heq : (fun x : ℝ => x ^ 2 * colD x⁻¹ β hi i) =ᶠ[𝓝 Λ]
      (fun x : ℝ => -∑ i' ∈ range i, (β (i' + 1) - β i') * x ^ (2 - hi i')) := by
    filter_upwards [Ioi_mem_nhds hΛ] with x hx
    simp only [colD, mul_neg, mul_sum, neg_inj]
    refine sum_congr rfl fun i' _ => ?_
    rw [inv_rpow hx.le, ← rpow_neg hx.le,
      show x ^ 2 * ((β (i' + 1) - β i') * x ^ (-hi i')) =
        (β (i' + 1) - β i') * (x ^ (2 : ℝ) * x ^ (-hi i')) by norm_cast; ring,
      ← rpow_add hx, ← sub_eq_add_neg]
  refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
  refine HasDerivAt.neg ?_
  have hsum := HasDerivAt.fun_sum (u := range i)
    (A := fun i' x => (β (i' + 1) - β i') * x ^ (2 - hi i'))
    (A' := fun i' => (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i'))
    (x := Λ) fun i' _ => by
      have hd := Real.hasDerivAt_rpow_const (p := 2 - hi i') (Or.inl hΛ.ne')
      rw [show (2 : ℝ) - hi i' - 1 = 1 - hi i' by ring] at hd
      simpa [mul_assoc] using hd.const_mul (β (i' + 1) - β i')
  exact hsum

/-- Along any well-formed blueprint tree with `1 ≤ βp` and `0 < ρp`, the function
`Λ ↦ Λ^2 * pathD Λ⁻¹ t P` is differentiable on `(0, ∞)` with derivative tending to `0` at `∞`. -/
private theorem pathD_inv_mul_sq_deriv :
    ∀ {d : ℕ} (t : BTree d) (βp ρp : ℝ), 1 ≤ βp → 0 < ρp → WF t βp ρp →
      ∀ P, IsPath t P →
        ∃ D : ℝ → ℝ, (∀ Λ : ℝ, 0 < Λ → HasDerivAt (fun x => x ^ 2 * pathD x⁻¹ t P) (D Λ) Λ) ∧
          Tendsto D atTop (𝓝 0)
  | _, .leaf, _, _, _, _, _, P, hP => by
    subst hP
    exact ⟨fun _ => 0, fun Λ _ => by simpa [pathD] using hasDerivAt_const Λ (0 : ℝ), tendsto_const_nhds⟩
  | d + 1, .node m β lo hi sub, βp, ρp, hβp, hρp, hWF, P, hP => by
    obtain ⟨i, rest, rfl, hi_lt, hrest⟩ := hP
    have hβ_mono : ∀ k, k < m → βp ≤ β k := by
      intro k hk
      induction k with
      | zero => rw [hWF.2.1]
      | succ k ih =>
        have hstep := hWF.2.2.1 k hk
        exact le_trans (ih (by omega)) (le_trans hstep.1 hstep.2)
    have hβi : 1 ≤ β i := le_trans hβp (hβ_mono i hi_lt)
    have hρi : 0 < nodeRad ρp m β hi i := lt_of_lt_of_le hρp (le_nodeRad ρp m β hi i)
    obtain ⟨D_sub, hD_sub_deriv, hD_sub_tend⟩ :=
      pathD_inv_mul_sq_deriv (sub i) (β i) (nodeRad ρp m β hi i) hβi hρi (hWF.2.2.2.2 i hi_lt) rest hrest
    let D_col : ℝ → ℝ := fun Λ =>
      -∑ i' ∈ range i, (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i')
    refine ⟨fun Λ => D_col Λ + D_sub Λ, ?_, ?_⟩
    · intro Λ hΛ
      have h1 := colD_inv_mul_sq_hasDerivAt β hi i hΛ
      have h2 := hD_sub_deriv Λ hΛ
      have hadd := h1.add h2
      refine hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only [pathD, mul_add]
      rfl
    · have hcol_tend : Tendsto D_col atTop (𝓝 0) := by
        have hterm : ∀ i' ∈ range i,
            Tendsto (fun Λ : ℝ => (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i')) atTop (𝓝 0) := by
          intro i' hi'
          have hi'_lt : i' < i := mem_range.mp hi'
          have hm2 : 2 ≤ m := by omega
          have hhi_gt1 : 1 < hi i' := by
            have hhi_ge : ∀ j, j < i → βp + 2 * ρp ≤ hi j := by
              intro j
              induction j with
              | zero => intro _; exact hWF.2.2.2.1 hm2
              | succ k ih =>
                intro hk
                have hstep1 := hWF.2.2.1 k (by omega)
                have hstep2 := hWF.2.2.1 (k + 1) (by omega)
                linarith [ih (by omega)]
            linarith [hhi_ge i' hi'_lt]
          have hneg : 0 < -(1 - hi i') := by linarith
          have hr : Tendsto (fun Λ : ℝ => Λ ^ (1 - hi i')) atTop (𝓝 0) := by
            have := tendsto_rpow_neg_atTop hneg
            simpa [neg_neg] using this
          simpa [mul_zero] using hr.const_mul ((β (i' + 1) - β i') * (2 - hi i'))
        have hsum_tend : ∀ (s : Finset ℕ), (∀ i' ∈ s,
            Tendsto (fun Λ : ℝ => (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i')) atTop (𝓝 0)) →
            Tendsto (fun Λ : ℝ => ∑ i' ∈ s, (β (i' + 1) - β i') * (2 - hi i') * Λ ^ (1 - hi i')) atTop (𝓝 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => intro _; simpa using tendsto_const_nhds
          | insert a s ha ih =>
            intro hs
            have h1 := hs a (Finset.mem_insert_self a s)
            have h2 := ih fun b hb => hs b (Finset.mem_insert_of_mem hb)
            have hadd := h1.add h2
            rw [add_zero] at hadd
            refine hadd.congr fun Λ => ?_
            rw [Finset.sum_insert ha]
        simpa [D_col, neg_zero] using (hsum_tend (range i) hterm).neg
      simpa [add_zero] using hcol_tend.add hD_sub_tend

/-- For a well-formed blueprint tree `WF t 1 ρ0` (`0 < ρ0`), there is a threshold `Λ_mono ≥ 1`
above which `Λ ↦ infOffset t Λ P` is antitone and continuous for every path `P` of `t`. -/
private theorem exists_infOffset_antitoneOn (t : BTree (n - 1)) {ρ0 : ℝ} (hρ0 : 0 < ρ0)
    (hWF : WF t 1 ρ0) :
    ∃ Λ_mono : ℝ, 1 ≤ Λ_mono ∧
      ∀ P, IsPath t P →
        AntitoneOn (fun Λ => infOffset t Λ P) (Set.Ici Λ_mono) ∧
        ContinuousOn (fun Λ => infOffset t Λ P) (Set.Ioi 0) := by
  have hall : ∀ P ∈ paths t, ∃ Λ_P : ℝ, 1 ≤ Λ_P ∧
      AntitoneOn (fun Λ => infOffset t Λ P) (Set.Ici Λ_P) ∧
      ContinuousOn (fun Λ => infOffset t Λ P) (Set.Ioi 0) := by
    intro P hPmem
    have hP : IsPath t P := (mem_paths_iff t P).mp hPmem
    obtain ⟨D, hD_deriv, hD_tend⟩ := pathD_inv_mul_sq_deriv t 1 ρ0 le_rfl hρ0 hWF P hP
    have hcont_neg : ContinuousOn (fun Λ : ℝ => -infOffset t Λ P) (Set.Ioi 0) := by
      intro Λ hΛ
      have hd : HasDerivAt (fun x : ℝ => x + x ^ 2 * pathD x⁻¹ t P) (1 + D Λ) Λ :=
        (hasDerivAt_id Λ).add (hD_deriv Λ hΛ)
      have heq : (fun x : ℝ => -infOffset t x P) = (fun x : ℝ => x + x ^ 2 * pathD x⁻¹ t P) := by
        funext x; simp [infOffset]; ring
      rw [heq]
      exact hd.continuousAt.continuousWithinAt
    have hcont : ContinuousOn (fun Λ : ℝ => infOffset t Λ P) (Set.Ioi 0) := by
      simpa using hcont_neg.neg
    have hev : ∀ᶠ Λ in atTop, (1 : ℝ) ≤ Λ ∧ -(1 / 2 : ℝ) ≤ D Λ :=
      (eventually_ge_atTop (1 : ℝ)).and
        (hD_tend.eventually (Ici_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)))
    obtain ⟨Λ_P, hΛ_P⟩ := eventually_atTop.mp hev
    have hΛ1 : 1 ≤ Λ_P := (hΛ_P Λ_P le_rfl).1
    have hmono : MonotoneOn (fun Λ : ℝ => -infOffset t Λ P) (Set.Ici Λ_P) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici Λ_P)
      · exact hcont_neg.mono fun x hx => lt_of_lt_of_le (by linarith : (0 : ℝ) < Λ_P) (Set.mem_Ici.mp hx)
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le (by linarith) (interior_subset hx)
        have hd : HasDerivAt (fun y : ℝ => y + y ^ 2 * pathD y⁻¹ t P) (1 + D x) x :=
          (hasDerivAt_id x).add (hD_deriv x hxpos)
        have heq : (fun y : ℝ => -infOffset t y P) = (fun y : ℝ => y + y ^ 2 * pathD y⁻¹ t P) := by
          funext y; simp [infOffset]; ring
        rw [heq]
        exact hd.differentiableAt.differentiableWithinAt
      · intro x hx
        have hxge : Λ_P ≤ x := interior_subset hx
        have hxpos : 0 < x := lt_of_lt_of_le (by linarith) hxge
        have hd : HasDerivAt (fun y : ℝ => y + y ^ 2 * pathD y⁻¹ t P) (1 + D x) x :=
          (hasDerivAt_id x).add (hD_deriv x hxpos)
        have heq : (fun y : ℝ => -infOffset t y P) = (fun y : ℝ => y + y ^ 2 * pathD y⁻¹ t P) := by
          funext y; simp [infOffset]; ring
        rw [heq, hd.deriv]
        linarith [(hΛ_P x hxge).2]
    refine ⟨Λ_P, hΛ1, ?_, hcont⟩
    intro x hx y hy hxy
    have := hmono hx hy hxy
    linarith
  choose Λf hΛf using fun (k : Fin (paths t).length) => hall ((paths t).get k) (List.get_mem _ _)
  let Λ_mono : ℝ := 1 + ∑ k : Fin (paths t).length, max (Λf k) 0
  have h1_le : 1 ≤ Λ_mono := by
    have : 0 ≤ ∑ k : Fin (paths t).length, max (Λf k) 0 :=
      Finset.sum_nonneg fun k _ => le_max_right _ _
    linarith
  have hle_mono : ∀ k : Fin (paths t).length, Λf k ≤ Λ_mono := fun k => by
    have h1 : max (Λf k) 0 ≤ ∑ j : Fin (paths t).length, max (Λf j) 0 :=
      Finset.single_le_sum (f := fun j => max (Λf j) 0) (fun j _ => le_max_right _ _) (mem_univ k)
    have h2 : Λf k ≤ max (Λf k) 0 := le_max_left _ _
    linarith
  refine ⟨Λ_mono, h1_le, fun P hP => ?_⟩
  obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ((mem_paths_iff t P).mpr hP)
  exact ⟨(hΛf k).2.1.mono (Set.Ici_subset_Ici.mpr (hle_mono k)), (hΛf k).2.2⟩

set_option maxHeartbeats 600000 in
/-- **Monotone continuous 1-parameter family of compact polyhedral trapping regions.** -/
theorem exists_compact_wr_family (hn : 1 ≤ n) (H : Finset (Fin n → ℝ))
    (hsym : ∀ h ∈ H, ∀ ρ : Equiv.Perm (Fin n), h ∘ ρ ∈ H) (δ : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Fin n → ℝ) (bf : ℝ → ι → ℝ)
      (Λ_min : ℝ),
      2 ≤ Λ_min ∧
      (∀ i, AntitoneOn (fun Λ => bf Λ i) (Set.Ici Λ_min)) ∧
      (∀ i, ContinuousOn (fun Λ => bf Λ i) (Set.Ici Λ_min)) ∧
      (∀ y₀ : Fin n → ℝ, (∀ q, 0 < y₀ q) →
        ∃ Λ_y : ℝ, Λ_min ≤ Λ_y ∧ ∀ Λ, Λ_y ≤ Λ → ∀ i, bf Λ i < fdot (a i) y₀) ∧
      (∀ Λ : ℝ, Λ_min ≤ Λ →
        ∃ (R' η : ℝ), 0 < R' ∧ 0 < η ∧ η ≤ Λ ∧
          (∀ x, (∀ i, bf Λ i ≤ fdot (a i) x) → ∀ q, η ≤ x q ∧ x q ≤ Λ) ∧
          (∀ x, (∀ i, bf Λ i - R' ≤ fdot (a i) x) → ∀ q, 0 < x q ∧ x q ≤ 2 * Λ) ∧
          (∀ σ, 0 ≤ σ → σ ≤ R' → ∀ x : Fin n → ℝ,
            (∀ i, bf Λ i - σ ≤ fdot (a i) x) → ∀ i, fdot (a i) x = bf Λ i - σ →
            ∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log (x q))) := by
  -- 1. Polynomial-scale zero-separating region family (lower barrier)
  obtain ⟨ι₁, hF₁, hN₁, a₁, bf₁, C₁, hC₁pos, hbf₁_mono, hbf₁_cont, ha₁_pos, hpoly⟩ :=
    exists_zsh_poly_family hn H hsym
  obtain ⟨Λ₀, hΛ₀1, hΛ₀⟩ := hpoly δ
  -- 2. Infinity blueprint tree with fixed box exponent B = C₁ * eexp H 0 + 5
  set B : ℝ := C₁ * eexp H 0 + 5 with hBdef
  have hB1 : 1 ≤ B := by
    have := eexp_pos H 0; nlinarith
  set HkInf : List (ℕ → ℝ) := H.toList.map infTransform with hHkInf
  obtain ⟨t, ρ0, hρ0, hWF, hGP, κ, hκ, s₀, hs₀, hs₀', hpD, hval_min⟩ :=
    level_validity_min (n - 1) HkInf B hB1
  obtain ⟨Λ_mono, hΛ_mono1, hinf_mono⟩ := exists_infOffset_antitoneOn t hρ0 hWF
  -- 3. Fixed threshold Λ_min independent of any point x₀
  set Klog : ℝ := (δ + 2 * hmaxH H * log (2 * (n : ℝ))) / κ + log 2 with hKlog
  have hΛ_min_ex : ∃ Λ_min : ℝ,
      2 ≤ Λ_min ∧ ∀ Λ : ℝ, Λ_min ≤ Λ →
        Λ₀ ≤ Λ ∧ 2 ≤ Λ ∧ s₀⁻¹ < Λ ∧ Λ_mono ≤ Λ ∧
        (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) ∧ exp Klog ≤ Λ := by
    have ht3 : ∀ᶠ Λ : ℝ in atTop, (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3)).eventually
        (eventually_ge_atTop ((2 : ℝ) ^ (B + 1)))
    have hev : ∀ᶠ Λ in atTop,
        Λ₀ ≤ Λ ∧ 2 ≤ Λ ∧ s₀⁻¹ < Λ ∧ Λ_mono ≤ Λ ∧
        (2 : ℝ) ^ (B + 1) ≤ Λ ^ (3 : ℝ) ∧ exp Klog ≤ Λ :=
      (eventually_ge_atTop Λ₀).and ((eventually_ge_atTop 2).and
        ((eventually_gt_atTop s₀⁻¹).and ((eventually_ge_atTop Λ_mono).and
          (ht3.and (eventually_ge_atTop (exp Klog))))))
    obtain ⟨Λ_min, hΛ_min⟩ := eventually_atTop.mp hev
    exact ⟨Λ_min, (hΛ_min Λ_min le_rfl).2.1, hΛ_min⟩
  obtain ⟨Λ_min, hΛ_min2, hΛ_minP⟩ := hΛ_min_ex
  -- 4. Infinity facet index type and normals (independent of Λ)
  let ι₂ := Fin (paths t).length × Equiv.Perm (Fin n)
  let Pof₂ : ι₂ → List ℕ := fun j => (paths t).get j.1
  have hPof₂ : ∀ j : ι₂, IsPath t (Pof₂ j) := fun j =>
    (mem_paths_iff t _).mp (List.get_mem _ _)
  have hidx₂ : ∀ P, IsPath t P → ∃ k : Fin (paths t).length, (paths t).get k = P := fun P hP =>
    List.mem_iff_get.mp ((mem_paths_iff t P).mpr hP)
  obtain ⟨kwall, hkwall⟩ := hidx₂ (wallPath t) (isPath_wallPath t 1 ρ0 hWF)
  let a₂ : ι₂ → Fin n → ℝ := fun j => infNormal t (Pof₂ j) ∘ j.2
  have hadot₂ : ∀ (j : ι₂) (x : Fin n → ℝ),
      fdot (a₂ j) x = fdot (infNormal t (Pof₂ j)) (x ∘ j.2.symm) := by
    intro j x; rw [fdot_comp_perm]; simp [a₂]
  have hwall_dot : ∀ x : Fin n → ℝ, fdot (a₂ ⟨kwall, 1⟩) x = -∑ r : Fin n, x r := by
    intro x
    rw [hadot₂]
    have hP : Pof₂ ⟨kwall, 1⟩ = wallPath t := hkwall
    rw [hP]
    unfold fdot
    rw [← Finset.sum_neg_distrib]
    refine sum_congr rfl fun r _ => ?_
    rw [infNormal_wallPath hWF r]; simp only [Function.comp_apply, neg_mul, one_mul]; rfl
  let bf : ℝ → ι₁ ⊕ ι₂ → ℝ := fun Λ =>
    Sum.elim (bf₁ (Λ ^ (-C₁))) (fun j => infOffset t Λ (Pof₂ j))
  refine ⟨ι₁ ⊕ ι₂, @instFintypeSum _ _ hF₁ inferInstance, ⟨Sum.inl hN₁.some⟩,
    Sum.elim a₁ a₂, bf, Λ_min, hΛ_min2, ?_, ?_, ?_, fun Λ hΛ_ge_min => ?_⟩
  · -- AntitoneOn on [Λ_min, ∞)
    intro i x hx y hy hxy
    have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx, hΛ_min2]
    have hypos : 0 < y := by linarith [Set.mem_Ici.mp hy, hΛ_min2]
    cases i with
    | inl i₁ =>
      simp only [bf, Sum.elim_inl]
      apply hbf₁_mono i₁ (rpow_pos_of_pos hypos _) (rpow_pos_of_pos hxpos _)
      exact rpow_le_rpow_of_nonpos hxpos hxy (by linarith)
    | inr j₂ =>
      simp only [bf, Sum.elim_inr]
      have hx_m : Λ_mono ≤ x := (hΛ_minP x hx).2.2.2.1
      have hy_m : Λ_mono ≤ y := (hΛ_minP y hy).2.2.2.1
      exact (hinf_mono (Pof₂ j₂) (hPof₂ j₂)).1 hx_m hy_m hxy
  · -- ContinuousOn on [Λ_min, ∞)
    intro i
    cases i with
    | inl i₁ =>
      simp only [bf, Sum.elim_inl]
      refine (hbf₁_cont i₁).comp ?_ ?_
      · intro x hx
        have hxpos : 0 < x := by linarith [Set.mem_Ici.mp hx, hΛ_min2]
        exact (continuousAt_rpow_const x (-C₁) (Or.inl hxpos.ne')).continuousWithinAt
      · intro x hx
        exact rpow_pos_of_pos (by linarith [Set.mem_Ici.mp hx, hΛ_min2]) _
    | inr j₂ =>
      simp only [bf, Sum.elim_inr]
      exact (hinf_mono (Pof₂ j₂) (hPof₂ j₂)).2.mono fun x hx =>
        Set.mem_Ioi.mpr (by linarith [Set.mem_Ici.mp hx, hΛ_min2])
  · -- Strict containment of any positive point y₀ for sufficiently large Λ
    intro y₀ hy₀
    obtain ⟨μ, hμ, _, hμle⟩ := exists_pos_le_of_forall_pos (List.finRange n)
      (fun q => y₀ q / 2) (fun q _ => by have := hy₀ q; positivity)
    have hμ' : ∀ q, μ ≤ y₀ q / 2 := fun q => hμle q (List.mem_finRange q)
    set S₀ : ℝ := ∑ q : Fin n, y₀ q with hS₀def
    have htend_eps : Tendsto (fun Λ : ℝ => Λ ^ (-C₁)) atTop (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_rpow_neg_atTop hC₁pos) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with Λ hΛ
      exact rpow_pos_of_pos hΛ _
    have hev_μ : ∀ᶠ Λ in atTop, ∀ m ∈ range n, (Λ ^ (-C₁)) ^ eexp H m < μ / 2 := by
      have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ m ∈ range n, ε ^ eexp H m < μ / 2 := by
        rw [Filter.eventually_all_finset]
        exact fun m _ => eventually_small (eexp_pos H m) (by positivity)
      exact htend_eps.eventually h1
    have hev_y : ∀ᶠ Λ in atTop,
        Λ_min ≤ Λ ∧ (4 / 3) * (S₀ + 1) ≤ Λ ∧
        ∀ m ∈ range n, (Λ ^ (-C₁)) ^ eexp H m < μ / 2 :=
      (eventually_ge_atTop Λ_min).and ((eventually_ge_atTop ((4 / 3) * (S₀ + 1))).and hev_μ)
    obtain ⟨Λ_y, hΛ_y⟩ := eventually_atTop.mp hev_y
    refine ⟨Λ_y, (hΛ_y Λ_y le_rfl).1, fun Λ hΛ i => ?_⟩
    obtain ⟨hΛ_ge_min, hΛS₀, hΛμ⟩ := hΛ_y Λ hΛ
    obtain ⟨hΛ_ge, hΛ2, hΛs₀, _, _, _⟩ := hΛ_minP Λ hΛ_ge_min
    have hΛpos : 0 < Λ := by linarith
    cases i with
    | inl i₁ =>
      simp only [bf, Sum.elim_inl]
      obtain ⟨_, _, hstart₁, _, _, _⟩ := hΛ₀ Λ hΛ_ge
      have h1 := hstart₁ μ hμ (fun m hm => hΛμ m (mem_range.mpr hm)) (fun q => y₀ q / 2) hμ' i₁
      have h2 := ha₁_pos i₁ y₀ hy₀
      have h3 : fdot (a₁ i₁) (fun q => y₀ q / 2) = fdot (a₁ i₁) y₀ / 2 := by
        simp only [fdot, sum_div]
        exact sum_congr rfl fun q _ => by ring
      linarith
    | inr j₂ =>
      simp only [bf, Sum.elim_inr]
      rw [hadot₂]
      set P := Pof₂ j₂ with hPdef
      have hP := hPof₂ j₂
      have hge : -S₀ ≤ fdot (infNormal t P) (y₀ ∘ j₂.2.symm) := by
        unfold fdot
        have hS₀' : S₀ = ∑ q : Fin n, (y₀ ∘ j₂.2.symm) q := by
          rw [hS₀def]; exact (Equiv.sum_comp j₂.2.symm y₀).symm
        rw [hS₀', ← Finset.sum_neg_distrib]
        refine sum_le_sum fun q _ => ?_
        have hge1 : -1 ≤ infNormal t P q := by
          simp only [infNormal]
          split_ifs with h0
          · exact le_rfl
          · have := leafB_ge_one t ρ0 hWF P hP (q.val - 1) (by omega)
            linarith
        have hxpos' : 0 < (y₀ ∘ j₂.2.symm) q := hy₀ _
        nlinarith
      have hs_pos : 0 < Λ⁻¹ := inv_pos.mpr hΛpos
      have hs_lt : Λ⁻¹ < s₀ := by
        rw [inv_lt_comm₀ hΛpos hs₀]; exact hΛs₀
      have hpD_bound := hpD Λ⁻¹ hs_pos hs_lt P hP
      have hΛ2pD : -(Λ / 4) ≤ Λ ^ 2 * pathD Λ⁻¹ t P := by
        have h1 : Λ ^ 2 * (-(Λ⁻¹ / 4)) ≤ Λ ^ 2 * pathD Λ⁻¹ t P :=
          mul_le_mul_of_nonneg_left hpD_bound (by positivity)
        have h2 : Λ ^ 2 * (-(Λ⁻¹ / 4)) = -(Λ / 4) := by field_simp
        linarith
      simp only [infOffset]
      linarith
  -- Box, band, and active-facet validity for every Λ ≥ Λ_min
  obtain ⟨hΛ_ge, hΛ2, hΛs₀, _, hΛbox, hΛKlog⟩ := hΛ_minP Λ hΛ_ge_min
  have hΛpos : 0 < Λ := by linarith
  have hΛne : Λ ≠ 0 := hΛpos.ne'
  obtain ⟨hε₁0, hε₁1, _, hfloor₁, hband₁, hvalid₁⟩ := hΛ₀ Λ hΛ_ge
  set ε₁ : ℝ := Λ ^ (-C₁) with hε₁def
  set s : ℝ := Λ⁻¹ with hsdef
  have hs_pos : 0 < s := inv_pos.mpr hΛpos
  have hs_lt : s < s₀ := by
    rw [hsdef, inv_lt_comm₀ hΛpos hs₀]; exact hΛs₀
  let b₂ : ι₂ → ℝ := fun j => infOffset t Λ (Pof₂ j)
  have hwall_b : b₂ ⟨kwall, 1⟩ = -Λ := by
    simp only [b₂, Pof₂, hkwall, infOffset, pathD_wallPath, mul_zero, sub_zero]
  set η : ℝ := ε₁ ^ eexp H 0 with hηdef
  have hηpos : 0 < η := rpow_pos_of_pos hε₁0 _
  set R' : ℝ := η / 2 with hR'def
  have hR'pos : 0 < R' := by positivity
  have hηlt1 : η < 1 := rpow_lt_one hε₁0.le hε₁1 (eexp_pos H 0)
  have hR'leΛ : R' ≤ Λ / 4 := by linarith
  change ∃ (R' η : ℝ), 0 < R' ∧ 0 < η ∧ η ≤ Λ ∧
    (∀ x, (∀ i, Sum.elim (bf₁ ε₁) b₂ i ≤ fdot (Sum.elim a₁ a₂ i) x) → ∀ q, η ≤ x q ∧ x q ≤ Λ) ∧
    (∀ x, (∀ i, Sum.elim (bf₁ ε₁) b₂ i - R' ≤ fdot (Sum.elim a₁ a₂ i) x) → ∀ q, 0 < x q ∧ x q ≤ 2 * Λ) ∧
    (∀ σ, 0 ≤ σ → σ ≤ R' → ∀ x : Fin n → ℝ,
      (∀ i, Sum.elim (bf₁ ε₁) b₂ i - σ ≤ fdot (Sum.elim a₁ a₂ i) x) →
      ∀ i, fdot (Sum.elim a₁ a₂ i) x = Sum.elim (bf₁ ε₁) b₂ i - σ →
      ∀ h ∈ H, fdot (Sum.elim a₁ a₂ i) h < 0 → δ ≤ ∑ q, h q * log (x q))
  refine ⟨R', η, hR'pos, hηpos, by linarith, ?_, ?_, ?_⟩
  · -- Every point in the region lies in [η, Λ]ⁿ
    intro x hx q
    constructor
    · exact hfloor₁ x (fun i₁ => hx (Sum.inl i₁)) q
    · have hwall := hx (Sum.inr ⟨kwall, 1⟩)
      simp only [Sum.elim_inr] at hwall
      rw [hwall_dot, hwall_b] at hwall
      have hnn : ∀ r : Fin n, 0 ≤ x r := fun r =>
        le_trans hηpos.le (hfloor₁ x (fun i₁ => hx (Sum.inl i₁)) r)
      have hle : x q ≤ ∑ r : Fin n, x r :=
        single_le_sum (f := x) (fun r _ => hnn r) (mem_univ q)
      linarith
  · -- Every point in the R'-band is strictly positive and bounded by 2 * Λ
    intro x hx q
    have hxpos : ∀ r, 0 < x r := fun r => by
      have h1 := hband₁ x (fun i₁ => hx (Sum.inl i₁)) r
      linarith
    refine ⟨hxpos q, ?_⟩
    have hwall := hx (Sum.inr ⟨kwall, 1⟩)
    simp only [Sum.elim_inr] at hwall
    rw [hwall_dot, hwall_b] at hwall
    have hle : x q ≤ ∑ r : Fin n, x r :=
      single_le_sum (f := x) (fun r _ => (hxpos r).le) (mem_univ q)
    linarith
  · -- Validity on every active facet of every shifted band σ ∈ [0, R']
    intro σ hσ0 hσ x hxfac i hact h hh hneg
    have hxpos : ∀ q, 0 < x q := fun q => by
      have h1 := hband₁ x (fun i₁ => by
        have := hxfac (Sum.inl i₁); simp only [Sum.elim_inl] at this; linarith) q
      linarith
    have hxsum : ∑ r : Fin n, x r ≤ Λ + σ := by
      have hwall := hxfac (Sum.inr ⟨kwall, 1⟩)
      simp only [Sum.elim_inr] at hwall
      rw [hwall_dot, hwall_b] at hwall
      linarith
    have hx2Λ : ∀ q, x q ≤ 2 * Λ := fun q => by
      have hle : x q ≤ ∑ r : Fin n, x r :=
        single_le_sum (f := x) (fun r _ => (hxpos r).le) (mem_univ q)
      linarith
    cases i with
    | inl i₁ =>
      exact hvalid₁ σ hσ0 hσ x hxpos hx2Λ (fun i₁' => hxfac (Sum.inl i₁')) i₁ hact h hh hneg
    | inr j₂ =>
      obtain ⟨k, pm⟩ := j₂
      set P := Pof₂ ⟨k, pm⟩ with hPdef
      have hP := hPof₂ ⟨k, pm⟩
      set y : Fin n → ℝ := x ∘ pm.symm with hydef
      set N : Fin n → ℝ := infNormal t P with hNdef
      have hval₂ : ∀ (g : Equiv.Perm (Fin n)) (P' : List ℕ), IsPath t P' →
          infOffset t Λ P' - σ ≤ fdot (infNormal t P') (x ∘ g) := by
        intro g P' hP'
        obtain ⟨k', hk'⟩ := hidx₂ P' hP'
        have := hxfac (Sum.inr ⟨k', g.symm⟩)
        simp only [Sum.elim_inr] at this
        rw [hadot₂] at this
        simp only [Pof₂, b₂, hk', Equiv.symm_symm] at this
        exact this
      have hyval : fdot N y = infOffset t Λ P - σ := by
        have := hact
        simp only [Sum.elim_inr] at this
        rw [hadot₂] at this
        exact this
      have hmin_perm : ∀ ρ : Equiv.Perm (Fin n), fdot N y ≤ fdot N (y ∘ ρ) := by
        intro ρ
        rw [hyval]
        have := hval₂ (ρ.trans pm.symm) P hP
        have hcomp : y ∘ ρ = x ∘ ⇑(ρ.trans pm.symm) := by funext q; simp [hydef]
        rw [hcomp]; exact this
      set V : (Fin n → ℝ) → Prop := fun y' => ∀ h' ∈ H, fdot N h' < 0 →
        δ ≤ ∑ q, h' q * log (y' q) with hVdef
      have hNmono : Monotone N := infNormal_monotone hWF hP
      have hVswap : ∀ (y' : Fin n → ℝ) (q r : Fin n), N q = N r →
          (V (y' ∘ Equiv.swap q r) ↔ V y') := by
        intro y' q r hqr
        set τ := Equiv.swap q r
        have hNτ : N ∘ τ = N := by
          funext u
          simp only [Function.comp_apply, τ]
          rcases eq_or_ne u q with rfl | huq
          · rw [Equiv.swap_apply_left]; exact hqr.symm
          · rcases eq_or_ne u r with rfl | hur
            · rw [Equiv.swap_apply_right]; exact hqr
            · rw [Equiv.swap_apply_of_ne_of_ne huq hur]
        have hdot : ∀ h', fdot N (h' ∘ τ) = fdot N h' := by
          intro h'; rw [fdot_comp_perm, Equiv.symm_swap, hNτ]
        constructor
        · intro hV h' hh' hneg'
          have h1 := hV (h' ∘ τ) (hsym h' hh' τ) (by rw [hdot]; exact hneg')
          rw [sum_log_comp_perm] at h1
          have : (h' ∘ τ) ∘ ⇑τ.symm = h' := by funext u; simp
          rwa [this] at h1
        · intro hV h' hh' hneg'
          rw [sum_log_comp_perm]
          exact hV _ (hsym h' hh' τ.symm) (by rw [Equiv.symm_swap]; rw [hdot]; exact hneg')
      have hsorted : ∀ ρ : Equiv.Perm (Fin n), Antitone (y ∘ ρ) → fdot N (y ∘ ρ) = fdot N y →
          V (y ∘ ρ) := by
        intro ρ hanti heq
        set z : Fin n → ℝ := y ∘ ρ with hzdef
        have hz_eq_x : z = x ∘ ⇑(ρ.trans pm.symm) := by funext q; simp [hzdef, hydef]
        have hzpos : ∀ q, 0 < z q := fun q => hxpos _
        have hz2Λ : ∀ q, z q ≤ 2 * Λ := fun q => hx2Λ _
        have hzfloor : ∀ q, R' ≤ z q := fun q =>
          hband₁ x (fun i₁ => by
            have := hxfac (Sum.inl i₁); simp only [Sum.elim_inl] at this; linarith) _
        have hzact : fdot (infNormal t P) z = infOffset t Λ P - σ := by
          rw [← hNdef, heq, hyval]
        have hzall : ∀ Q, IsPath t Q → infOffset t Λ Q - σ ≤ fdot (infNormal t Q) z := by
          intro Q hQ
          rw [hz_eq_x]
          exact hval₂ (ρ.trans pm.symm) Q hQ
        -- Lower bound on z 0: Λ / (2n) ≤ z 0
        have hz0_low : Λ / (2 * (n : ℝ)) ≤ z ⟨0, hn⟩ := by
          have hpD_bound := hpD s hs_pos hs_lt P hP
          have hΛ2pD : -(Λ / 4) ≤ Λ ^ 2 * pathD s t P := by
            have h1 : Λ ^ 2 * (-(s / 4)) ≤ Λ ^ 2 * pathD s t P :=
              mul_le_mul_of_nonneg_left hpD_bound (by positivity)
            have h2 : Λ ^ 2 * (-(s / 4)) = -(Λ / 4) := by rw [hsdef]; field_simp
            linarith
          have hdot_ge : -(∑ q : Fin n, z q) ≤ fdot (infNormal t P) z := by
            unfold fdot
            rw [← Finset.sum_neg_distrib]
            refine sum_le_sum fun q _ => ?_
            have hge1 : -1 ≤ infNormal t P q := by
              simp only [infNormal]
              split_ifs with h0
              · exact le_rfl
              · linarith [leafB_ge_one t ρ0 hWF P hP (q.val - 1) (by omega)]
            nlinarith [hzpos q]
          have hsum_le : ∑ q : Fin n, z q ≤ (n : ℝ) * z ⟨0, hn⟩ := by
            calc ∑ q : Fin n, z q ≤ ∑ _q : Fin n, z ⟨0, hn⟩ :=
                  sum_le_sum fun q _ => hanti (show (⟨0, hn⟩ : Fin n) ≤ q from Nat.zero_le _)
              _ = (n : ℝ) * z ⟨0, hn⟩ := by simp
          simp only [infOffset] at hzact
          have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        -- Rescaled coordinates w i = Λ⁻² * z i
        let w : ℕ → ℝ := fun i => if hi : i < n then Λ⁻¹ ^ 2 * z ⟨i, hi⟩ else 1
        have hwpos : ∀ i, 0 < w i := fun i => by
          dsimp only [w]; split_ifs with hi
          · exact mul_pos (sq_pos_of_pos hs_pos) (hzpos _)
          · exact one_pos
        have hwdesc : ∀ i, i < n - 1 → w (i + 1) ≤ w i := fun i hi => by
          dsimp only [w]
          split_ifs with h1 h2
          · exact mul_le_mul_of_nonneg_left
              (hanti (show (⟨i, h2⟩ : Fin n) ≤ ⟨i + 1, h1⟩ from Nat.le_succ i))
              (sq_nonneg Λ⁻¹)
          · omega
          · omega
          · omega
        have hw0_low : s / (2 * (((n - 1 : ℕ) : ℝ) + 1)) ≤ w 0 := by
          dsimp only [w]
          split_ifs with h0
          · have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
              have : (n - 1) + 1 = n := by omega
              exact_mod_cast this
            rw [hn_cast]
            have h1 : Λ⁻¹ ^ 2 * (Λ / (2 * (n : ℝ))) ≤ Λ⁻¹ ^ 2 * z ⟨0, h0⟩ :=
              mul_le_mul_of_nonneg_left hz0_low (sq_nonneg Λ⁻¹)
            have h2 : Λ⁻¹ ^ 2 * (Λ / (2 * (n : ℝ))) = s / (2 * (n : ℝ)) := by
              rw [hsdef]; field_simp
            linarith
          · omega
        have hw0_up : w 0 ≤ 2 * s := by
          dsimp only [w]
          split_ifs with h0
          · have h1 : Λ⁻¹ ^ 2 * z ⟨0, h0⟩ ≤ Λ⁻¹ ^ 2 * (2 * Λ) :=
              mul_le_mul_of_nonneg_left (hz2Λ _) (sq_nonneg Λ⁻¹)
            have h2 : Λ⁻¹ ^ 2 * (2 * Λ) = 2 * s := by rw [hsdef]; field_simp
            linarith
          · omega
        have hwbox : w 0 ^ B ≤ w (n - 1) := by
          have hw0_le : w 0 ^ B ≤ (2 * s) ^ B :=
            rpow_le_rpow (hwpos 0).le hw0_up (by linarith)
          have hwm_ge : Λ⁻¹ ^ 2 * R' ≤ w (n - 1) := by
            dsimp only [w]
            split_ifs with h1
            · exact mul_le_mul_of_nonneg_left (hzfloor _) (sq_nonneg Λ⁻¹)
            · omega
          have hpow1 : (2 * s) ^ B = (2 : ℝ) ^ B * Λ ^ (-B) := by
            rw [mul_rpow (by norm_num) hs_pos.le, hsdef, inv_rpow hΛpos.le, rpow_neg hΛpos.le]
          have hpow2 : Λ⁻¹ ^ 2 * R' = (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by
            have hinv2 : (Λ⁻¹ : ℝ) ^ 2 = Λ ^ (-2 : ℝ) := by
              rw [rpow_neg hΛpos.le, rpow_two, inv_pow]
            have hrpow_η : (Λ ^ (-C₁)) ^ eexp H 0 = Λ ^ (-C₁ * eexp H 0) :=
              (rpow_mul hΛpos.le (-C₁) (eexp H 0)).symm
            have hmul : Λ ^ (-2 : ℝ) * Λ ^ (-C₁ * eexp H 0) = Λ ^ (-(C₁ * eexp H 0 + 2)) := by
              rw [← rpow_add hΛpos]; congr 1; ring
            calc Λ⁻¹ ^ 2 * R'
                = Λ ^ (-2 : ℝ) * ((Λ ^ (-C₁)) ^ eexp H 0 / 2) := by rw [hR'def, hηdef, hε₁def, hinv2]
              _ = (1 / 2) * (Λ ^ (-2 : ℝ) * Λ ^ (-C₁ * eexp H 0)) := by rw [hrpow_η]; ring
              _ = (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by rw [hmul]
          have hkey : (2 : ℝ) ^ B * Λ ^ (-B) ≤ (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by
            have hsplit : Λ ^ (-B) = Λ ^ (-(C₁ * eexp H 0 + 2)) * Λ ^ (-3 : ℝ) := by
              rw [← rpow_add hΛpos]; congr 1; rw [hBdef]; ring
            have hΛ3 : (2 : ℝ) ^ B * Λ ^ (-3 : ℝ) ≤ 1 / 2 := by
              rw [rpow_neg hΛpos.le]
              have hΛ3pos : 0 < Λ ^ (3 : ℝ) := rpow_pos_of_pos hΛpos _
              have h2B1 : (2 : ℝ) ^ (B + 1) = 2 * (2 : ℝ) ^ B := by
                rw [rpow_add (by norm_num : (0 : ℝ) < 2), rpow_one]; ring
              have hdiv : (2 : ℝ) ^ B / Λ ^ (3 : ℝ) ≤ 1 / 2 := by
                rw [div_le_iff₀ hΛ3pos]; linarith
              simpa [div_eq_mul_inv] using hdiv
            have hpos' : 0 < Λ ^ (-(C₁ * eexp H 0 + 2)) := rpow_pos_of_pos hΛpos _
            calc (2 : ℝ) ^ B * Λ ^ (-B)
                = ((2 : ℝ) ^ B * Λ ^ (-3 : ℝ)) * Λ ^ (-(C₁ * eexp H 0 + 2)) := by rw [hsplit]; ring
              _ ≤ (1 / 2) * Λ ^ (-(C₁ * eexp H 0 + 2)) :=
                  mul_le_mul_of_nonneg_right hΛ3 hpos'.le
          linarith
        -- P minimizes BTree.val s t Q (fun l => w (l + 1))
        have hmin_val : ∀ Q, IsPath t Q →
            BTree.val s t P (fun l => w (l + 1)) ≤ BTree.val s t Q (fun l => w (l + 1)) := by
          intro Q hQ
          have hQfac := hzall Q hQ
          have hws : ∀ l, l < n - 1 → w (l + 1) = Λ⁻¹ ^ 2 * extZ z (l + 1) := fun l hl => by
            dsimp only [w]; unfold extZ
            split_ifs <;> [rfl; omega]
          have hPeq := fdot_infNormal_add_pathD hn t Λ hΛne P hP z (fun l => w (l + 1)) hws
          have hQeq := fdot_infNormal_add_pathD hn t Λ hΛne Q hQ z (fun l => w (l + 1)) hws
          simp only [infOffset] at hzact hQfac
          have hΛ2pos : 0 < Λ ^ 2 := sq_pos_of_pos hΛpos
          have hmul : Λ ^ 2 * BTree.val s t P (fun l => w (l + 1)) ≤
              Λ ^ 2 * BTree.val s t Q (fun l => w (l + 1)) := by
            rw [hsdef]; linarith
          exact le_of_mul_le_mul_left hmul hΛ2pos
        intro h' hh' hneg'
        have hmem : infTransform h' ∈ HkInf :=
          List.mem_map.mpr ⟨h', Finset.mem_toList.mpr hh', rfl⟩
        have hndot : normalDot (n - 1) t P (infTransform h') < 0 := by
          rwa [← fdot_infNormal_eq_normalDot hn t P h']
        have hlv := hval_min s hs_pos hs_lt w hwpos hwdesc hw0_low hw0_up hwbox P hP hmin_val
          (infTransform h') hmem hndot
        have hid := sum_infTransform_log hn Λ hΛpos h' z hzpos
        have hlv' : κ * (-log (w 0)) ≤
            ∑ q : Fin n, h' q * log (z q) +
              2 * (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) := by
          exact le_trans hlv (le_of_eq hid)
        -- Bound `-log (w 0) ≥ log Λ - log 2`
        have hneglogw0 : log Λ - log 2 ≤ -log (w 0) := by
          have h1 := log_le_log (hwpos 0) hw0_up
          rw [log_mul (by norm_num) hs_pos.ne', hsdef, log_inv] at h1
          linarith
        -- Bound `|log Λ - log (z 0)| ≤ log (2n)`
        have habs_log : |log Λ - log (z ⟨0, hn⟩)| ≤ log (2 * (n : ℝ)) := by
          have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [abs_le]
          constructor
          · have h1 := log_le_log (hzpos ⟨0, hn⟩) (hz2Λ ⟨0, hn⟩)
            rw [log_mul (by norm_num) hΛne] at h1
            have h2 : log 2 ≤ log (2 * (n : ℝ)) := log_le_log (by norm_num) (by linarith)
            linarith
          · have h1 := log_le_log (by positivity) hz0_low
            rw [log_div hΛne (by positivity)] at h1
            linarith
        have hsum_h_le : |∑ q : Fin n, h' q| ≤ hmaxH H :=
          le_trans (abs_sum_le_sum_abs _ _) (norm1_le_hmaxH hh')
        have hprod_le : 2 * (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) ≤
            2 * hmaxH H * log (2 * (n : ℝ)) := by
          have h1 : (∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩)) ≤
              |(∑ q : Fin n, h' q) * (log Λ - log (z ⟨0, hn⟩))| := le_abs_self _
          rw [abs_mul] at h1
          have h2 : |∑ q : Fin n, h' q| * |log Λ - log (z ⟨0, hn⟩)| ≤
              hmaxH H * log (2 * (n : ℝ)) :=
            mul_le_mul hsum_h_le habs_log (abs_nonneg _) (hmaxH_nonneg H)
          linarith
        have hlogΛ_ge : Klog ≤ log Λ := by
          have h1 := log_le_log (exp_pos Klog) hΛKlog
          rwa [log_exp] at h1
        have hκlog : δ + 2 * hmaxH H * log (2 * (n : ℝ)) ≤ κ * (log Λ - log 2) := by
          have h1 : (δ + 2 * hmaxH H * log (2 * (n : ℝ))) / κ ≤ log Λ - log 2 := by
            rw [hKlog] at hlogΛ_ge; linarith only [hlogΛ_ge]
          have h2 := (div_le_iff₀ hκ).mp h1
          linarith only [h2]
        have hκw : κ * (log Λ - log 2) ≤ κ * (-log (w 0)) :=
          mul_le_mul_of_nonneg_left hneglogw0 hκ.le
        linarith only [hκlog, hκw, hlv', hprod_le]
      have hVy := sort_reduce N hNmono V hVswap y hmin_perm hsorted 1 (by simp)
      have hVy' : V y := by simpa using hVy
      have hdotπ : fdot (a₂ ⟨k, pm⟩) h = fdot N (h ∘ pm.symm) := hadot₂ ⟨k, pm⟩ h
      simp only [Sum.elim_inr] at hneg
      rw [hdotπ] at hneg
      have := hVy' (h ∘ pm.symm) (hsym h hh _) hneg
      have hre : ∑ q, (h ∘ pm.symm) q * log (y q) = ∑ q, h q * log (x q) :=
        Equiv.sum_comp pm.symm (fun q => h q * log (x q))
      linarith [hre]

/-- **Compact polyhedral trapping region in arbitrary dimension.** -/
theorem exists_compact_wr_region (hn : 1 ≤ n) (H : Finset (Fin n → ℝ))
    (hsym : ∀ h ∈ H, ∀ ρ : Equiv.Perm (Fin n), h ∘ ρ ∈ H)
    (δ : ℝ) (x₀ : Fin n → ℝ) (hx₀ : ∀ q, 0 < x₀ q) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (a : ι → Fin n → ℝ) (b : ι → ℝ)
      (R' η M : ℝ),
      0 < R' ∧ 0 < η ∧ η ≤ M ∧
      (∀ i, b i ≤ fdot (a i) x₀) ∧
      (∀ x, (∀ i, b i ≤ fdot (a i) x) → ∀ q, η ≤ x q ∧ x q ≤ M) ∧
      (∀ x, (∀ i, b i - R' ≤ fdot (a i) x) → ∀ q, 0 < x q ∧ x q ≤ 2 * M) ∧
      (∀ σ, 0 ≤ σ → σ ≤ R' → ∀ x : Fin n → ℝ,
        (∀ i, b i - σ ≤ fdot (a i) x) → ∀ i, fdot (a i) x = b i - σ →
        ∀ h ∈ H, fdot (a i) h < 0 → δ ≤ ∑ q, h q * log (x q)) := by
  obtain ⟨ι, hF, hN, a, bf, Λ_min, _, _, _, hcont, hslice⟩ :=
    exists_compact_wr_family hn H hsym δ
  obtain ⟨Λ, hΛ_min, hΛx₀⟩ := hcont x₀ hx₀
  obtain ⟨R', η, hR', hη, hηΛ, hbox, hband, hval⟩ := hslice Λ hΛ_min
  exact ⟨ι, hF, hN, a, bf Λ, R', η, Λ, hR', hη, hηΛ,
    fun i => (hΛx₀ Λ le_rfl i).le, hbox, hband, hval⟩

end Persistence
end CRNT
