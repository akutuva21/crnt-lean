import CRNT.Stochastic.StationaryPermanence.BoundaryLift

/-!
# Uniform short legal descent words for large-mass states (Step G)

Milestone 5 (Part 1) of `docs/stochastic-permanence-plan.md`:

For **every** finite weakly reversible mass-action network `N` and positive anchor family
`o V / V → xstar > 0`, there exist uniform constants `R₀ ≥ 1`, `V₀ ≥ 1`, `η > 0`, `L_desc ≥ 1`,
`M_desc ≥ 1` such that for every `V ≥ V₀`, every `N_mass ≥ R₀ * V`, and every count `x`
reachable from `o V` with total mass `∑ q, (x q : ℝ) ≥ N_mass / 8`:

There exist a legal reaction word `w : List N.R` (`w.length ≤ L_desc`) and a nonzero nonnegative
integer vector `u : S → ℕ` (`∃ q, 1 ≤ u q`, `∀ q, u q ≤ M_desc`) such that:
1. `∀ q, 0 < u q → η * N_mass ≤ (x q : ℝ)` (only heavy coordinates are depleted);
2. `w` is genuinely fireable from `x`, lands at `x - u`, and is repeatable any `k` times
   (landing at `x - k • u`) as long as `∀ q, 0 < u q → k * M_desc + L_desc * M_step ≤ x q`
   — in particular for `k = O(log N_mass)` repetitions, leaving all coordinates outside `supp(u)`
   completely unchanged after each repetition!

Proof ingredients (zero `sorry`s, standard axioms only):
* `rat_system_approx`: elementary strong-induction approximation of real solutions of a
  homogeneous rational linear system by rational solutions;
* `exists_int_stoich_on_support`: extracts a nonzero nonnegative integer vector `u` in
  `N.stoichSubspace` supported on `J` from any real `z ∈ N.stoichSubspace` positive on `J` and
  `0` off `J`;
* `exists_wr_neg_word`: realizes `-u` by a fixed reaction word `w_J` via weak reversibility;
* `exists_prep_word_bound`: Dickson's lemma (`WellQuasiOrdered.pi`) uniform length bound for
  preparing off-support stock `≥ T_J` on `Jᶜ`, paired with exact weak-reversibility reversal
  `revWord` that restores `Jᶜ` without needing any extra stock on `Jᶜ`;
* `exists_heavy_valid_support`: compactness extraction of `R₀, V₀, η` for `∑ x ≥ N_mass / 8`.
-/

open Finset Real Filter Topology Set
open scoped BigOperators

namespace CRNT.Network.StationaryPermanence

variable {S : Type} [DecidableEq S] [Fintype S]

/-! ### Rational approximation of homogeneous rational linear systems -/

/-- Any real solution of a finite homogeneous rational linear system `∑ i, M j i * x i = 0`
can be approximated coordinatewise within any `ε > 0` by a rational solution. -/
private theorem rat_system_approx {κ : Type} [Fintype κ] :
    ∀ (n : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι], Fintype.card ι = n →
      ∀ (M : κ → ι → ℚ) (x : ι → ℝ),
        (∀ j : κ, ∑ i : ι, (M j i : ℝ) * x i = 0) →
        ∀ ε : ℝ, 0 < ε →
          ∃ q : ι → ℚ, (∀ j : κ, ∑ i : ι, M j i * q i = 0) ∧ ∀ i : ι, |(q i : ℝ) - x i| < ε := by
  intro n
  induction n with
  | zero =>
      intro ι _ _ hcard M x _ ε _
      haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hcard
      exact ⟨fun i => isEmptyElim i, fun j => by simp, fun i => isEmptyElim i⟩
  | succ n ih =>
      intro ι _ _ hcard M x hx ε hε
      by_cases hzero : ∀ j i, M j i = 0
      · -- Trivial system: approximate each coordinate independently
        have hrat : ∀ i : ι, ∃ q : ℚ, |(q : ℝ) - x i| < ε := fun i => by
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x i - ε < x i + ε by linarith)
          exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
        choose q hq using hrat
        exact ⟨q, fun j => Finset.sum_eq_zero fun i _ => by simp [hzero j i], hq⟩
      · push Not at hzero
        obtain ⟨j₀, i₀, hM0⟩ := hzero
        -- Eliminate variable `i₀` using equation `j₀`
        let ι' := {i : ι // i ≠ i₀}
        have hcard' : Fintype.card ι' = n := by
          have h1 : Fintype.card {i : ι // ¬ (i = i₀)} = Fintype.card ι - Fintype.card {i : ι // i = i₀} :=
            Fintype.card_subtype_compl (fun i : ι => i = i₀)
          have h2 : Fintype.card {i : ι // i = i₀} = 1 := Fintype.card_unique
          change Fintype.card {i : ι // ¬ (i = i₀)} = n
          omega
        let coeff : ι' → ℚ := fun i => -(M j₀ i.1 / M j₀ i₀)
        let M' : κ → ι' → ℚ := fun j i => M j i.1 + M j i₀ * coeff i
        have hM0R : (M j₀ i₀ : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hM0
        -- `x i₀ = ∑ i' : ι', coeff i' * x i'.1`
        have hxi₀ : x i₀ = ∑ i : ι', (coeff i : ℝ) * x i.1 := by
          have h0 := hx j₀
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
          have herase : ∑ i ∈ Finset.univ.erase i₀, (M j₀ i : ℝ) * x i =
              ∑ i : ι', (M j₀ i.1 : ℝ) * x i.1 := by
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [herase] at h0
          have h1 : (M j₀ i₀ : ℝ) * x i₀ = -∑ i : ι', (M j₀ i.1 : ℝ) * x i.1 := by linarith
          calc x i₀ = ((M j₀ i₀ : ℝ) * x i₀) / (M j₀ i₀ : ℝ) := by field_simp [hM0R]
            _ = (-∑ i : ι', (M j₀ i.1 : ℝ) * x i.1) / (M j₀ i₀ : ℝ) := by rw [h1]
            _ = ∑ i : ι', (coeff i : ℝ) * x i.1 := by
                rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [coeff, Rat.cast_neg, Rat.cast_div]; ring
        -- `x|_{ι'}` solves `M'`
        have hx' : ∀ j : κ, ∑ i : ι', (M' j i : ℝ) * x i.1 = 0 := by
          intro j
          have h0 := hx j
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at h0
          have herase : ∑ i ∈ Finset.univ.erase i₀, (M j i : ℝ) * x i =
              ∑ i : ι', (M j i.1 : ℝ) * x i.1 := by
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
              (fun _ _ => rfl)
          rw [herase, hxi₀, Finset.mul_sum, ← Finset.sum_add_distrib] at h0
          rw [← h0]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [M', Rat.cast_add, Rat.cast_mul]; ring
        -- Apply IH to `(M', x|_{ι'})` with tighter tolerance `ε'`
        set C_c : ℝ := 1 + ∑ i : ι', |(coeff i : ℝ)| with hC_c_def
        have hC_c_pos : 0 < C_c := by
          have : 0 ≤ ∑ i : ι', |(coeff i : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          linarith
        obtain ⟨q', hq'_sol, hq'_approx⟩ := ih hcard' M' (fun i => x i.1) hx' (ε / C_c) (div_pos hε hC_c_pos)
        let q : ι → ℚ := fun i => if h : i = i₀ then ∑ i' : ι', coeff i' * q' i' else q' ⟨i, h⟩
        refine ⟨q, fun j => ?_, fun i => ?_⟩
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
          have herase : ∑ i ∈ Finset.univ.erase i₀, M j i * q i =
              ∑ i' : ι', M j i'.1 * q' i' := by
            refine Finset.sum_bij (fun i hi => ⟨i, (Finset.mem_erase.mp hi).1⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun i _ => ⟨i.1, Finset.mem_erase.mpr ⟨i.2, Finset.mem_univ _⟩, rfl⟩)
              (fun i hi => by dsimp [q]; rw [dite_eq_right (Finset.mem_erase.mp hi).1])
          rw [herase]
          have hqi₀ : q i₀ = ∑ i' : ι', coeff i' * q' i' := dite_eq_left rfl
          rw [hqi₀, Finset.mul_sum, ← Finset.sum_add_distrib]
          have heq : ∑ i' : ι', (M j i₀ * (coeff i' * q' i') + M j i'.1 * q' i') =
              ∑ i' : ι', M' j i' * q' i' :=
            Finset.sum_congr rfl fun i' _ => by dsimp [M']; ring
          rw [heq]
          exact hq'_sol j
        · by_cases hi : i = i₀
          · rw [hi]
            have hqi₀ : (q i₀ : ℝ) = ∑ i' : ι', (coeff i' : ℝ) * (q' i' : ℝ) := by
              simp only [q, ↓reduceDIte, Rat.cast_sum, Rat.cast_mul]
            rw [hqi₀, hxi₀, ← Finset.sum_sub_distrib]
            calc |∑ i' : ι', ((coeff i' : ℝ) * (q' i' : ℝ) - (coeff i' : ℝ) * x i'.1)|
                ≤ ∑ i' : ι', |(coeff i' : ℝ) * (q' i' : ℝ) - (coeff i' : ℝ) * x i'.1| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ i' : ι', |(coeff i' : ℝ)| * (ε / C_c) := by
                  refine Finset.sum_le_sum fun i' _ => ?_
                  rw [← mul_sub, abs_mul]
                  exact mul_le_mul_of_nonneg_left (hq'_approx i').le (abs_nonneg _)
              _ = (∑ i' : ι', |(coeff i' : ℝ)|) * (ε / C_c) := (Finset.sum_mul _ _ _).symm
              _ < C_c * (ε / C_c) := by
                  refine mul_lt_mul_of_pos_right (by linarith [hC_c_def]) (div_pos hε hC_c_pos)
              _ = ε := mul_div_cancel₀ ε hC_c_pos.ne'
          · have hqi : q i = q' ⟨i, hi⟩ := dite_eq_right hi
            rw [hqi]
            have hC1 : 1 ≤ C_c := by
              have : 0 ≤ ∑ i' : ι', |(coeff i' : ℝ)| := Finset.sum_nonneg fun _ _ => abs_nonneg _
              linarith
            exact lt_of_lt_of_le (hq'_approx ⟨i, hi⟩) (div_le_self hε.le hC1)

/-- If `N.stoichSubspace` contains a real vector `z` strictly positive on `J` and `0` off `J`,
then there exists an integer combination `c : N.R → ℤ` of reaction vectors whose sum is
strictly positive on `J` and `0` off `J`. -/
private theorem exists_int_stoich_on_support (N : Network S) (J : Finset S)
    (hz : ∃ z ∈ N.stoichSubspace, (∀ q ∈ J, 0 < z q) ∧ (∀ q ∉ J, z q = 0)) :
    ∃ (c : N.R → ℤ) (u : S → ℕ),
      (∀ q ∈ J, 1 ≤ u q) ∧ (∀ q ∉ J, u q = 0) ∧
      (∀ q : S, (∑ r : N.R, (c r : ℝ) * N.reactionVector r q) = (u q : ℝ)) := by
  classical
  obtain ⟨z, hz_mem, hz_pos, hz_zero⟩ := hz
  -- Express `z` as a real linear combination `∑ r, a r • N.reactionVector r`
  have hspan : ∃ a : N.R → ℝ, ∀ q : S, ∑ r : N.R, a r * N.reactionVector r q = z q := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz_mem
    · rintro _ ⟨r, rfl⟩
      refine ⟨fun r' => if r' = r then 1 else 0, fun q => by simp⟩
    · exact ⟨fun _ => 0, fun q => by simp⟩
    · rintro x y _ _ ⟨ax, hax⟩ ⟨ay, hay⟩
      refine ⟨fun r => ax r + ay r, fun q => ?_⟩
      simp only [add_mul, Finset.sum_add_distrib, Pi.add_apply, hax q, hay q]
    · rintro t x _ ⟨ax, hax⟩
      refine ⟨fun r => t * ax r, fun q => ?_⟩
      simp only [mul_assoc, ← Finset.mul_sum, Pi.smul_apply, smul_eq_mul, hax q]
  obtain ⟨a, ha⟩ := hspan
  -- Rational matrix `M` for the equations `q ∉ J`
  let vQ : S → N.R → ℚ := fun q r =>
    ((N.reaction r).target q : ℚ) - ((N.reaction r).source q : ℚ)
  have hvQ_cast : ∀ q r, (vQ q r : ℝ) = N.reactionVector r q := fun q r => by
    simp [vQ, reactionVector, Reaction.vector]
  let κ := {q : S // q ∉ J}
  let M : κ → N.R → ℚ := fun q r => vQ q.1 r
  have ha_sol : ∀ j : κ, ∑ r : N.R, (M j r : ℝ) * a r = 0 := fun j => by
    have h1 := ha j.1
    rw [hz_zero j.1 j.2] at h1
    simpa only [M, hvQ_cast, mul_comm] using h1
  -- Tolerance `ε > 0` small enough to preserve positivity on `J`
  by_cases hJemp : J = ∅
  · subst hJemp
    exact ⟨fun _ => 0, fun _ => 0, fun _ h => absurd h (Finset.notMem_empty _),
      fun _ _ => rfl, fun q => by simp⟩
  · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJemp
    set z_min : ℝ := J.inf' hJne z with hz_min_def
    have hz_min_pos : 0 < z_min := (Finset.lt_inf'_iff hJne).mpr fun q hq => hz_pos q hq
    set M_v : ℝ := 1 + ∑ q : S, ∑ r : N.R, |N.reactionVector r q| with hM_v_def
    have hM_v_pos : 0 < M_v := by
      have : 0 ≤ ∑ q : S, ∑ r : N.R, |N.reactionVector r q| :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    obtain ⟨q_rat, hq_sol, hq_approx⟩ :=
      rat_system_approx (Fintype.card N.R) rfl M a ha_sol (z_min / (2 * M_v)) (by positivity)
    -- Clear denominators using `D = ∏ r, (q_rat r).den ≥ 1`
    set D : ℕ := ∏ r : N.R, (q_rat r).den with hD_def
    have hD_pos : 0 < D := Finset.prod_pos fun r _ => (q_rat r).pos
    let c : N.R → ℤ := fun r => (q_rat r).num * ((D / (q_rat r).den : ℕ) : ℤ)
    have hc_eq : ∀ r : N.R, (c r : ℚ) = (D : ℚ) * q_rat r := by
      intro r
      have hdvd : (q_rat r).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ r)
      have hden_ne : ((q_rat r).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q_rat r).pos.ne'
      have hD_div : ((D / (q_rat r).den : ℕ) : ℚ) * ((q_rat r).den : ℚ) = (D : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hrat_eq : q_rat r = ((q_rat r).num : ℚ) / ((q_rat r).den : ℚ) := (Rat.num_div_den _).symm
      calc (c r : ℚ)
          = ((q_rat r).num : ℚ) * ((D / (q_rat r).den : ℕ) : ℚ) := by
            simp only [c, Int.cast_mul, Int.cast_natCast]
        _ = (((D / (q_rat r).den : ℕ) : ℚ) * ((q_rat r).den : ℚ)) *
              (((q_rat r).num : ℚ) / ((q_rat r).den : ℚ)) := by
            field_simp [hden_ne]
        _ = (D : ℚ) * q_rat r := by rw [hD_div, ← hrat_eq]
    -- Define integer result `v_int q = ∑ r, c r * (target q - source q)`
    let v_int : S → ℤ := fun q =>
      ∑ r : N.R, c r * (((N.reaction r).target q : ℤ) - ((N.reaction r).source q : ℤ))
    have hv_real : ∀ q : S, (v_int q : ℝ) = ∑ r : N.R, (c r : ℝ) * N.reactionVector r q := by
      intro q
      simp only [v_int, Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast,
        reactionVector, Reaction.vector]
    have hv_rat_scale : ∀ q : S, (v_int q : ℝ) = (D : ℝ) * ∑ r : N.R, (q_rat r : ℝ) * N.reactionVector r q := by
      intro q
      rw [hv_real q, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : (c r : ℝ) = (D : ℝ) * (q_rat r : ℝ) := by exact_mod_cast hc_eq r
      rw [h1]; ring
    have hv_zero : ∀ q ∉ J, v_int q = 0 := by
      intro q hq
      have h0 : ∑ r : N.R, M ⟨q, hq⟩ r * q_rat r = 0 := hq_sol ⟨q, hq⟩
      have h0R : (∑ r : N.R, (q_rat r : ℝ) * N.reactionVector r q) = 0 := by
        have hcast : ((∑ r : N.R, M ⟨q, hq⟩ r * q_rat r : ℚ) : ℝ) = 0 := by rw [h0]; simp
        simp only [Rat.cast_sum, Rat.cast_mul, M, hvQ_cast] at hcast
        rw [← hcast]
        exact Finset.sum_congr rfl fun r _ => by ring
      have h1 : (v_int q : ℝ) = 0 := by rw [hv_rat_scale q, h0R, mul_zero]
      exact_mod_cast h1
    have hv_pos : ∀ q ∈ J, 0 < v_int q := by
      intro q hq
      have hdiff : |(∑ r : N.R, (q_rat r : ℝ) * N.reactionVector r q) - z q| ≤ z_min / 2 := by
        rw [← ha q, ← Finset.sum_sub_distrib]
        calc |∑ r : N.R, ((q_rat r : ℝ) * N.reactionVector r q - a r * N.reactionVector r q)|
            ≤ ∑ r : N.R, |(q_rat r : ℝ) * N.reactionVector r q - a r * N.reactionVector r q| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ r : N.R, (z_min / (2 * M_v)) * |N.reactionVector r q| := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [← sub_mul, abs_mul]
              exact mul_le_mul_of_nonneg_right (hq_approx r).le (abs_nonneg _)
          _ = (z_min / (2 * M_v)) * ∑ r : N.R, |N.reactionVector r q| := (Finset.mul_sum _ _ _).symm
          _ ≤ (z_min / (2 * M_v)) * M_v := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h1 : ∑ r : N.R, |N.reactionVector r q| ≤
                  ∑ q' : S, ∑ r : N.R, |N.reactionVector r q'| :=
                Finset.single_le_sum (f := fun q' => ∑ r : N.R, |N.reactionVector r q'|)
                  (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ q)
              linarith [hM_v_def]
          _ = z_min / 2 := by field_simp [hM_v_pos.ne']
      have hz_ge : z_min ≤ z q := Finset.inf'_le z hq
      have hpos_sum : 0 < ∑ r : N.R, (q_rat r : ℝ) * N.reactionVector r q := by
        have := neg_abs_le ((∑ r : N.R, (q_rat r : ℝ) * N.reactionVector r q) - z q)
        linarith
      have hposR : (0 : ℝ) < (v_int q : ℝ) := by
        rw [hv_rat_scale q]; exact mul_pos (by exact_mod_cast hD_pos) hpos_sum
      exact_mod_cast hposR
    let u : S → ℕ := fun q => (v_int q).toNat
    refine ⟨c, u, fun q hq => ?_, fun q hq => ?_, fun q => ?_⟩
    · have := hv_pos q hq; dsimp [u]; omega
    · simp [u, hv_zero q hq]
    · rw [← hv_real q]
      have hnn : 0 ≤ v_int q := by
        by_cases hq : q ∈ J
        · exact (hv_pos q hq).le
        · rw [hv_zero q hq]
      have hcast : ((u q : ℕ) : ℤ) = v_int q := Int.toNat_of_nonneg hnn
      exact_mod_cast hcast.symm

/-! ### Weak-reversibility return paths and word reversal -/

/-- Extract a directed list of reactions from `N.Reaches c d` with net displacement `d - c`
and fireability from any state `b + c`. -/
private theorem exists_path_of_reaches (N : Network S) {c d : Complex S} (h : N.Reaches c d) :
    ∃ w : List N.R, ∀ b : S → ℕ,
      FireableAll N w (b + c) ∧ applyWordAll N w (b + c) = b + d := by
  induction h with
  | refl => exact ⟨[], fun b => ⟨trivial, rfl⟩⟩
  | @tail e d _ hed ih =>
      obtain ⟨w, hw⟩ := ih
      obtain ⟨r, hsrc, htgt⟩ := hed
      refine ⟨w ++ [r], fun b => ?_⟩
      obtain ⟨hfw, hres⟩ := hw b
      have hen : N.Enabled (b + e) r := fun q => by
        rw [hsrc]; simp only [Pi.add_apply]; omega
      have hfire : N.fireCount (b + e) r = b + d := by
        funext q
        rw [N.fireCount_of_enabled hen]
        simp only [Pi.add_apply, hsrc, htgt]
        omega
      have hhen : N.Enabled (applyWordAll N w (b + c)) r := hres.symm ▸ hen
      have hstep : ∀ (w' : List N.R) (u : S → ℕ), FireableAll N w' u →
          N.Enabled (applyWordAll N w' u) r →
          FireableAll N (w' ++ [r]) u ∧
            applyWordAll N (w' ++ [r]) u = N.fireCount (applyWordAll N w' u) r := by
        intro w'
        induction w' with
        | nil => intro u _ h'; exact ⟨⟨h', trivial⟩, rfl⟩
        | cons r' w'' ih'' =>
            intro u ⟨h1, h2⟩ h'
            obtain ⟨ha, hb⟩ := ih'' _ h2 h'
            exact ⟨⟨h1, ha⟩, hb⟩
      obtain ⟨hfw', hres'⟩ := hstep w (b + c) hfw hhen
      exact ⟨hfw', by rw [hres', hres, hfire]⟩

/-- Concatenation of fireable words. -/
private theorem fireableAll_append (N : Network S) (w₁ w₂ : List N.R) :
    ∀ u : S → ℕ, FireableAll N w₁ u → FireableAll N w₂ (applyWordAll N w₁ u) →
      FireableAll N (w₁ ++ w₂) u ∧
        applyWordAll N (w₁ ++ w₂) u = applyWordAll N w₂ (applyWordAll N w₁ u) := by
  induction w₁ with
  | nil => intro u _ h2; exact ⟨h2, rfl⟩
  | cons r w₁' ih =>
      intro u ⟨hen, hfw₁⟩ hfw₂
      obtain ⟨hfw, hres⟩ := ih (N.fireCount u r) hfw₁ hfw₂
      exact ⟨⟨hen, hfw⟩, hres⟩

/-- Concatenation of `J`-projected fireable words. -/
private theorem fireableOn_append (N : Network S) (J : Finset S) (w₁ w₂ : List N.R) :
    ∀ u : S → ℕ, FireableOn N J w₁ u → FireableOn N J w₂ (applyWordOn N J w₁ u) →
      FireableOn N J (w₁ ++ w₂) u ∧
        applyWordOn N J (w₁ ++ w₂) u = applyWordOn N J w₂ (applyWordOn N J w₁ u) := by
  induction w₁ with
  | nil => intro u _ h2; exact ⟨h2, rfl⟩
  | cons r w₁' ih =>
      intro u ⟨hen, hfw₁⟩ hfw₂
      obtain ⟨hfw, hres⟩ := ih (stepOn N J u r) hfw₁ hfw₂
      exact ⟨⟨hen, hfw⟩, hres⟩

/-- `FireableOn` and `applyWordOn` depend only on coordinates in `J`. -/
private theorem fireableOn_congr (N : Network S) (J : Finset S) (w : List N.R) :
    ∀ {x₁ x₂ : S → ℕ}, (∀ q ∈ J, x₁ q = x₂ q) →
      (FireableOn N J w x₁ ↔ FireableOn N J w x₂) ∧
      ∀ q ∈ J, applyWordOn N J w x₁ q = applyWordOn N J w x₂ q := by
  induction w with
  | nil => intro x₁ x₂ h; exact ⟨Iff.rfl, h⟩
  | cons r w ih =>
      intro x₁ x₂ h
      have hst : ∀ q ∈ J, stepOn N J x₁ r q = stepOn N J x₂ r q := fun q hq => by
        simp only [stepOn, hq, ↓reduceIte, h q hq]
      have heni : EnabledOn N J x₁ r ↔ EnabledOn N J x₂ r := by
        constructor <;> intro hh q hq <;> [rw [← h q hq]; rw [h q hq]] <;> exact hh q hq
      obtain ⟨ha, hb⟩ := ih hst
      exact ⟨and_congr heni ha, hb⟩

/-- Projecting a genuine fireable word to `J` preserves fireability and `J`-coordinates. -/
private theorem fireableOn_of_fireableAll' (N : Network S) (J : Finset S) (w : List N.R) :
    ∀ {u : S → ℕ}, FireableAll N w u →
      FireableOn N J w u ∧ ∀ q ∈ J, applyWordOn N J w u q = applyWordAll N w u q := by
  induction w with
  | nil => intro u _; exact ⟨trivial, fun _ _ => rfl⟩
  | cons r w ih =>
      intro u ⟨hen, hfw⟩
      obtain ⟨hfwJ, hresJ⟩ := ih hfw
      have hag : ∀ q ∈ J, stepOn N J u r q = N.fireCount u r q := fun q hq => by
        simp only [stepOn, hq, ↓reduceIte, N.fireCount_of_enabled hen]
      obtain ⟨ha, hb⟩ := fireableOn_congr N J w hag
      exact ⟨⟨fun q _ => hen q, ha.mpr hfwJ⟩, fun q hq => (hb q hq).trans (hresJ q hq)⟩

/-- Net real displacement of any fireable word `w` equals the sum of its reaction vectors. -/
private theorem applyWordAll_cast_sub (N : Network S) (w : List N.R) :
    ∀ u : S → ℕ, FireableAll N w u →
      ∀ q : S, (applyWordAll N w u q : ℝ) - (u q : ℝ) =
        (w.map fun r => N.reactionVector r q).sum := by
  induction w with
  | nil => intro u _ q; simp [applyWordAll]
  | cons r w ih =>
      intro u ⟨hen, hfw⟩ q
      have h1 := ih (N.fireCount u r) hfw q
      have h2 : (N.fireCount u r q : ℝ) - (u q : ℝ) = N.reactionVector r q := by
        have hfe : N.fireCount u r = N.jumpNextCount u r := by
          funext s; rw [N.fireCount_of_enabled hen]; rfl
        rw [hfe]; exact congrFun (jumpNextCount_cast_sub_eq N hen) q
      simp only [applyWordAll, List.map_cons, List.sum_cons]
      linarith

/-- Under weak reversibility, every reaction `r` has a return word `rev_r` undoing `r`
from any state `u` after `r` fires, with exact opposite reaction-vector sum on all of `S`. -/
private theorem exists_rev_word_on (N : Network S) (hWR : N.WeaklyReversible)
    (Jc : Finset S) :
    ∃ L_rev : ℕ, 1 ≤ L_rev ∧
      ∀ (w : List N.R) (u : S → ℕ), FireableOn N Jc w u →
        ∃ w_rev : List N.R, w_rev.length ≤ w.length * L_rev ∧
          FireableOn N Jc w_rev (applyWordOn N Jc w u) ∧
          (∀ q ∈ Jc, applyWordOn N Jc w_rev (applyWordOn N Jc w u) q = u q) ∧
          (∀ q : S, (w_rev.map fun r => N.reactionVector r q).sum =
            -(w.map fun r => N.reactionVector r q).sum) := by
  classical
  choose rev_of hrev_of using fun r : N.R => exists_path_of_reaches N (hWR r)
  have hrev_sum : ∀ r : N.R, ∀ q : S,
      ((rev_of r).map fun s => N.reactionVector s q).sum = -N.reactionVector r q := by
    intro r q
    obtain ⟨hfw, hres⟩ := hrev_of r 0
    have h1 := applyWordAll_cast_sub N (rev_of r) (0 + (N.reaction r).target) hfw q
    rw [hres] at h1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, reactionVector, Reaction.vector] at h1 ⊢
    linarith
  set L_rev : ℕ := 1 + Finset.univ.sup (fun r : N.R => (rev_of r).length) with hL_rev_def
  refine ⟨L_rev, by omega, fun w => ?_⟩
  induction w with
  | nil =>
      intro u _
      exact ⟨[], by simp, trivial, fun _ _ => rfl, fun _ => by simp⟩
  | cons r w ih =>
      intro u ⟨hen, hfw⟩
      obtain ⟨w_rev, hlen_rev, hfw_rev, hres_rev, hsum_rev⟩ := ih (stepOn N Jc u r) hfw
      let b : S → ℕ := fun q => u q - (N.reaction r).source q
      obtain ⟨hfw_r_all, hres_r_all⟩ := hrev_of r b
      obtain ⟨hfw_rJ, hres_rJ⟩ := fireableOn_of_fireableAll' N Jc (rev_of r) hfw_r_all
      have hagree : ∀ q ∈ Jc,
          applyWordOn N Jc w_rev (applyWordOn N Jc (r :: w) u) q = (b + (N.reaction r).target) q := by
        intro q hq
        change applyWordOn N Jc w_rev (applyWordOn N Jc w (stepOn N Jc u r)) q = _
        rw [hres_rev q hq]
        simp only [stepOn, hq, ↓reduceIte, Pi.add_apply, b]
      obtain ⟨hiff_r, heq_r⟩ := fireableOn_congr N Jc (rev_of r) hagree
      obtain ⟨hfw_cat, hres_cat⟩ := fireableOn_append N Jc w_rev (rev_of r)
        (applyWordOn N Jc (r :: w) u) hfw_rev (hiff_r.mpr hfw_rJ)
      refine ⟨w_rev ++ rev_of r, ?_, hfw_cat, fun q hq => ?_, fun q => ?_⟩
      · have hrlen : (rev_of r).length ≤ L_rev := by
          have := Finset.le_sup (f := fun r : N.R => (rev_of r).length) (Finset.mem_univ r)
          omega
        simp only [List.length_append, List.length_cons, Nat.succ_mul]
        omega
      · rw [hres_cat, heq_r q hq, hres_rJ q hq, hres_r_all]
        simp only [Pi.add_apply, b]
        have := hen q hq; omega
      · simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons,
          hsum_rev q, hrev_sum r q]
        ring

/-- Any list `w : List N.R` is fireable from any state `u` whose coordinates are at least
`w.length * M_step` (where `M_step` bounds every reaction source). -/
private theorem fireableAll_of_large (N : Network S) (M_step : ℕ)
    (hsrc : ∀ r q, (N.reaction r).source q ≤ M_step) (w : List N.R) :
    ∀ u : S → ℕ, (∀ q : S, w.length * M_step ≤ u q) → FireableAll N w u := by
  induction w with
  | nil => intro u _; trivial
  | cons r w ih =>
      intro u hu
      have hen : N.Enabled u r := fun q => by
        have h1 := hu q; have h2 := hsrc r q
        simp only [List.length_cons, Nat.add_mul, one_mul] at h1; omega
      refine ⟨hen, ih (N.fireCount u r) fun q => ?_⟩
      rw [N.fireCount_of_enabled hen]; dsimp only
      have h1 := hu q; have h2 := hsrc r q
      simp only [List.length_cons, Nat.add_mul, one_mul] at h1; omega

/-- Realize `-u` (where `u` is a nonnegative integer vector in `N.stoichSubspace`) by a fixed
reaction word `w_u` via weak reversibility. -/
private theorem exists_wr_neg_word (N : Network S) (hWR : N.WeaklyReversible)
    (c : N.R → ℤ) (u : S → ℕ)
    (hcu : ∀ q : S, ∑ r : N.R, (c r : ℝ) * N.reactionVector r q = (u q : ℝ)) :
    ∃ w_u : List N.R,
      ∀ q : S, (w_u.map fun r => N.reactionVector r q).sum = -(u q : ℝ) := by
  classical
  -- For each reaction `r`, obtain a return word `rev_r` with net vector `-N.reactionVector r`
  choose rev_of hrev_of using fun r : N.R => exists_path_of_reaches N (hWR r)
  have hrev_sum : ∀ r : N.R, ∀ q : S,
      ((rev_of r).map fun s => N.reactionVector s q).sum = -N.reactionVector r q := by
    intro r q
    obtain ⟨hfw, hres⟩ := hrev_of r 0
    have h1 := applyWordAll_cast_sub N (rev_of r) (0 + (N.reaction r).target) hfw q
    rw [hres] at h1
    simp only [Pi.add_apply, Pi.zero_apply, zero_add, reactionVector, Reaction.vector] at h1 ⊢
    linarith
  -- For each `r`, build a word realizing `(-c r) • N.reactionVector r`
  let piece : N.R → List N.R := fun r =>
    if 0 ≤ c r then (List.replicate (c r).toNat (rev_of r)).flatten
    else List.replicate (-c r).toNat r
  have hpiece_sum : ∀ r : N.R, ∀ q : S,
      ((piece r).map fun s => N.reactionVector s q).sum = -(c r : ℝ) * N.reactionVector r q := by
    intro r q
    dsimp [piece]
    split_ifs with hpos
    · have hrep : ∀ k : ℕ, (((List.replicate k (rev_of r)).flatten).map
          fun s => N.reactionVector s q).sum = (k : ℝ) * (-N.reactionVector r q) := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            simp only [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append,
              ih, hrev_sum r q, Nat.cast_add, Nat.cast_one]
            ring
      change (((List.replicate (c r).toNat (rev_of r)).flatten).map
        fun s => N.reactionVector s q).sum = _
      rw [hrep]
      have hcast : (((c r).toNat : ℕ) : ℤ) = c r := Int.toNat_of_nonneg hpos
      have hcastR : ((c r).toNat : ℝ) = (c r : ℝ) := by exact_mod_cast hcast
      rw [hcastR]; simp only [reactionVector, Reaction.vector]; ring
    · push Not at hpos
      have hrep : ∀ k : ℕ, ((List.replicate k r).map fun s => N.reactionVector s q).sum =
          (k : ℝ) * N.reactionVector r q := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            simp only [List.replicate_succ, List.map_cons, List.sum_cons, ih, Nat.cast_add,
              Nat.cast_one]
            ring
      change ((List.replicate (-c r).toNat r).map fun s => N.reactionVector s q).sum = _
      rw [hrep]
      have hcast : (((-c r).toNat : ℕ) : ℤ) = -c r := Int.toNat_of_nonneg (by omega)
      have hcastR : ((-c r).toNat : ℝ) = -(c r : ℝ) := by exact_mod_cast hcast
      rw [hcastR]; simp only [reactionVector, Reaction.vector]
  -- Concatenate `piece r` over all `r ∈ Finset.univ.toList`
  let w_u : List N.R := (Finset.univ.toList.map piece).flatten
  refine ⟨w_u, fun q => ?_⟩
  have hflat : ∀ (L : List N.R),
      (((L.map piece).flatten).map fun s => N.reactionVector s q).sum =
        (L.map fun r => -(c r : ℝ) * N.reactionVector r q).sum := by
    intro L
    induction L with
    | nil => simp
    | cons r L ih =>
        simp only [List.map_cons, List.flatten_cons, List.map_append, List.sum_append, ih,
          hpiece_sum r q, List.sum_cons]
  rw [hflat]
  have hsum : (Finset.univ.toList.map fun r => -(c r : ℝ) * N.reactionVector r q).sum =
      ∑ r : N.R, -(c r : ℝ) * N.reactionVector r q := by
    rw [Finset.sum_map_toList]
  rw [hsum]
  have hneg : ∑ r : N.R, -(c r : ℝ) * N.reactionVector r q =
      -(∑ r : N.R, (c r : ℝ) * N.reactionVector r q) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by ring
  rw [hneg, hcu q]

/-- Dickson uniform length bound for preparing `≥ T` on every coordinate of `Jc`. -/
private theorem exists_uniform_prep_length (N : Network S) (Jc : Finset S) (T : ℕ) :
    ∃ L_prep : ℕ, ∀ u : S → ℕ,
      (∃ w : List N.R, FireableOn N Jc w u ∧ ∀ q ∈ Jc, T ≤ applyWordOn N Jc w u q) →
      ∃ w : List N.R, w.length ≤ L_prep ∧ FireableOn N Jc w u ∧
        ∀ q ∈ Jc, T ≤ applyWordOn N Jc w u q := by
  classical
  let Good : (S → ℕ) → Prop := fun u =>
    ∃ w : List N.R, FireableOn N Jc w u ∧ ∀ q ∈ Jc, T ≤ applyWordOn N Jc w u q
  by_contra hno
  push Not at hno
  have hstep : ∀ L : ℕ, ∃ u : S → ℕ, Good u ∧
      ∀ w : List N.R, FireableOn N Jc w u → (∀ q ∈ Jc, T ≤ applyWordOn N Jc w u q) →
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
      FireableOn N Jc w (nextPair k).1 ∧
      ∀ q ∈ Jc, T ≤ applyWordOn N Jc w (nextPair k).1 q := by
    intro k
    cases k with
    | zero =>
        exact ⟨(hstep 0).choose_spec.1.choose, rfl, (hstep 0).choose_spec.1.choose_spec⟩
    | succ k =>
        exact ⟨(hstep (nextPair k).2).choose_spec.1.choose, rfl,
          (hstep (nextPair k).2).choose_spec.1.choose_spec⟩
  have hmin_gt : ∀ k, ∀ w : List N.R, FireableOn N Jc w (nextPair (k + 1)).1 →
      (∀ q ∈ Jc, T ≤ applyWordOn N Jc w (nextPair (k + 1)).1 q) →
      (nextPair k).2 < w.length := fun k => (hstep (nextPair k).2).choose_spec.2
  have hmono_len : StrictMono (fun k => (nextPair k).2) := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨w, hwl, hfw, hinc⟩ := hlen_witness (k + 1)
    rw [← hwl]
    exact hmin_gt k w hfw hinc
  -- Upward monotonicity of `FireableOn` and `applyWordOn`
  have hmono_on : ∀ (w : List N.R) (u v : S → ℕ), (∀ q ∈ Jc, u q ≤ v q) →
      FireableOn N Jc w u →
      FireableOn N Jc w v ∧ ∀ q ∈ Jc, applyWordOn N Jc w u q ≤ applyWordOn N Jc w v q := by
    intro w
    induction w with
    | nil => intro u v huv _; exact ⟨trivial, huv⟩
    | cons r w' ih =>
        intro u v huv ⟨hen, hfw⟩
        have henv : EnabledOn N Jc v r := fun q hq => le_trans (hen q hq) (huv q hq)
        have hst : ∀ q ∈ Jc, stepOn N Jc u r q ≤ stepOn N Jc v r q := fun q hq => by
          simp only [stepOn, hq, ↓reduceIte]
          have h1 := hen q hq; have h2 := huv q hq; omega
        obtain ⟨hfwv, hresv⟩ := ih _ _ hst hfw
        exact ⟨⟨henv, hfwv⟩, hresv⟩
  have hwqo : WellQuasiOrdered (fun a b : S → ℕ => ∀ q : S, a q ≤ b q) :=
    WellQuasiOrdered.pi fun _ => wellQuasiOrdered_le
  obtain ⟨i, j, hij, hle⟩ := hwqo (fun k => (nextPair k).1)
  obtain ⟨wi, hwil, hfwi, hinci⟩ := hlen_witness i
  obtain ⟨hfwj, hresj⟩ := hmono_on wi _ _ (fun q _ => hle q) hfwi
  have hincj : ∀ q ∈ Jc, T ≤ applyWordOn N Jc wi (nextPair j).1 q := fun q hq =>
    le_trans (hinci q hq) (hresj q hq)
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hgt : (nextPair j').2 < wi.length := hmin_gt j' wi hfwj hincj
  have hle_len : (nextPair i).2 ≤ (nextPair j').2 := hmono_len.monotone (by omega)
  omega

/-- Lifting a `Jc`-fireable word `w` to full `FireableAll` when all coordinates outside `Jc`
are at least `w.length * M_step`. -/
private theorem fireableAll_of_fireableOn_and_large (N : Network S) (Jc : Finset S) (M_step : ℕ)
    (hsrc : ∀ r q, (N.reaction r).source q ≤ M_step) (w : List N.R) :
    ∀ u : S → ℕ, FireableOn N Jc w u → (∀ q ∉ Jc, w.length * M_step ≤ u q) →
      FireableAll N w u ∧ ∀ q ∈ Jc, applyWordAll N w u q = applyWordOn N Jc w u q := by
  induction w with
  | nil => intro u _ _; exact ⟨trivial, fun _ _ => rfl⟩
  | cons r w ih =>
      intro u ⟨henJ, hfwJ⟩ hlarge
      have hen : N.Enabled u r := fun q => by
        by_cases hq : q ∈ Jc
        · exact henJ q hq
        · have h1 := hlarge q hq; have h2 := hsrc r q
          simp only [List.length_cons, Nat.add_mul, one_mul] at h1; omega
      have hagree : ∀ q ∈ Jc, N.fireCount u r q = stepOn N Jc u r q := fun q hq => by
        simp only [N.fireCount_of_enabled hen, stepOn, hq, ↓reduceIte]
      obtain ⟨hiff, heq⟩ := fireableOn_congr N Jc w hagree
      have hlarge' : ∀ q ∉ Jc, w.length * M_step ≤ N.fireCount u r q := fun q hq => by
        rw [N.fireCount_of_enabled hen]; dsimp only
        have h1 := hlarge q hq; have h2 := hsrc r q
        simp only [List.length_cons, Nat.add_mul, one_mul] at h1; omega
      obtain ⟨hfw_all, hres_all⟩ := ih (N.fireCount u r) (hiff.mpr hfwJ) hlarge'
      exact ⟨⟨hen, hfw_all⟩, fun q hq => (hres_all q hq).trans (heq q hq)⟩

/-! ### Main uniform descent-word theorem (Step G) -/

/-- A subset `J ⊆ S` is a valid positive stoichiometric support if `N.stoichSubspace` contains a
vector strictly positive on `J` and `0` off `J`. -/
def IsValidStoichSupport (N : Network S) (J : Finset S) : Prop :=
  J.Nonempty ∧ ∃ z ∈ N.stoichSubspace, (∀ q ∈ J, 0 < z q) ∧ (∀ q ∉ J, z q = 0)

/-- Compactness lemma: any reachable count `x` with large mass `∑ x ≥ N_mass / 8` (for `V ≥ V₀`
and `N_mass ≥ R₀ * V`) has a valid positive stoichiometric support `J` on which every coordinate
is at least `η * N_mass`. -/
private theorem exists_heavy_valid_support (N : Network S) [Nonempty S] (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S)
    (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q))) :
    ∃ (R₀ V₀ η : ℝ), 1 ≤ R₀ ∧ 1 ≤ V₀ ∧ 0 < η ∧
      ∀ (V N_mass : ℝ) (x : S → ℕ),
        V₀ ≤ V → R₀ * V ≤ N_mass →
        (N.jumpSystem κ).ReachPos (o V) x →
        N_mass / 8 ≤ ∑ q : S, (x q : ℝ) →
        ∃ J : Finset S, IsValidStoichSupport N J ∧ ∀ q ∈ J, η * N_mass ≤ (x q : ℝ) := by
  classical
  by_contra hno
  push Not at hno
  have hseq : ∀ k : ℕ, ∃ (V N_mass : ℝ) (x : S → ℕ),
      ((k : ℝ) + 1) ≤ V ∧ ((k : ℝ) + 1) * V ≤ N_mass ∧
      (N.jumpSystem κ).ReachPos (o V) x ∧
      N_mass / 8 ≤ ∑ q : S, (x q : ℝ) ∧
      ∀ J : Finset S, IsValidStoichSupport N J →
        ∃ q ∈ J, (x q : ℝ) < (1 / ((k : ℝ) + 1)) * N_mass := by
    intro k
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hno ((k : ℝ) + 1) ((k : ℝ) + 1) (1 / ((k : ℝ) + 1)) hk1 hk1 (by positivity)
  choose Vs Ns xs hVs hNs hreach hmass hbad using hseq
  let Ms : ℕ → ℝ := fun k => ∑ q : S, (xs k q : ℝ)
  have hMs_pos : ∀ k, 0 < Ms k := fun k => by
    have hV : 0 < Vs k := by linarith [hVs k, Nat.cast_nonneg (α := ℝ) k]
    have hN : 0 < Ns k := by
      have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      nlinarith [hNs k]
    linarith [hmass k]
  let zs : ℕ → Concentration S := fun k q => (xs k q : ℝ) / Ms k
  have hzs_Icc : ∀ k, zs k ∈ Set.Icc (0 : Concentration S) (fun _ => 1) := fun k =>
    ⟨fun q => div_nonneg (Nat.cast_nonneg _) (hMs_pos k).le,
     fun q => (div_le_one (hMs_pos k)).mpr (Finset.single_le_sum (f := fun q' => (xs k q' : ℝ))
       (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ q))⟩
  obtain ⟨z_lim, hz_lim_mem, φ, hφ_mono, hφ_tendsto⟩ := isCompact_Icc.tendsto_subseq hzs_Icc
  -- `∑ q, z_lim q = 1`
  have hz_sum1 : ∑ q : S, z_lim q = 1 := by
    have h1 : Tendsto (fun k => ∑ q : S, zs (φ k) q) atTop (𝓝 (∑ q : S, z_lim q)) :=
      tendsto_finsetSum _ fun q _ => (tendsto_pi_nhds.mp hφ_tendsto) q
    have h2 : ∀ k, ∑ q : S, zs (φ k) q = 1 := fun k => by
      dsimp [zs]; rw [← Finset.sum_div, div_self (hMs_pos (φ k)).ne']
    exact tendsto_nhds_unique h1 (by simp [h2])
  -- `o (Vs (φ k)) / Ms (φ k) → 0`
  have hVs_atTop : Tendsto (fun k => Vs (φ k)) atTop atTop :=
    tendsto_atTop_mono (fun k => hVs (φ k))
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
  have hVM_zero : Tendsto (fun k => Vs (φ k) / Ms (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k => 8 / ((φ k : ℝ) + 1))
      (fun k => div_nonneg (by linarith [hVs (φ k), Nat.cast_nonneg (α := ℝ) (φ k)])
        (hMs_pos (φ k)).le) (fun k => ?_) ?_
    · show Vs (φ k) / Ms (φ k) ≤ 8 / ((φ k : ℝ) + 1)
      have hV : 0 < Vs (φ k) := by linarith [hVs (φ k), Nat.cast_nonneg (α := ℝ) (φ k)]
      have hM : ((φ k : ℝ) + 1) * Vs (φ k) / 8 ≤ Ms (φ k) := by linarith [hNs (φ k), hmass (φ k)]
      rw [div_le_div_iff₀ (hMs_pos (φ k)) (by positivity)]
      linarith
    · exact tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hφ_mono.tendsto_atTop)
  have ho_zero : Tendsto (fun k => fun q => (o (Vs (φ k)) q : ℝ) / Ms (φ k)) atTop (𝓝 0) := by
    rw [tendsto_pi_nhds]
    intro q
    have h1 : Tendsto (fun k => ((o (Vs (φ k)) q : ℝ) / Vs (φ k)) * (Vs (φ k) / Ms (φ k)))
        atTop (𝓝 (xstar q * 0)) := ((ho q).comp hVs_atTop).mul hVM_zero
    rw [mul_zero] at h1
    refine h1.congr' (Filter.Eventually.of_forall fun k => ?_)
    have hV : (Vs (φ k)) ≠ 0 := by linarith [hVs (φ k), Nat.cast_nonneg (α := ℝ) (φ k)]
    field_simp [hV]
  -- `z_lim ∈ N.stoichSubspace`
  have hz_stoich : z_lim ∈ N.stoichSubspace := by
    have hS_closed : IsClosed (N.stoichSubspace : Set (Concentration S)) :=
      N.stoichSubspace.isClosed_of_finiteDimensional
    have hsub := hS_closed.mem_of_tendsto (hφ_tendsto.sub ho_zero)
      (Filter.Eventually.of_forall fun k =>
        scaled_sub_mem_stoichSubspace_of_reachPos N κ (hreach (φ k)) (Ms (φ k)))
    simpa using hsub
  -- `J = {q | 0 < z_lim q}` is a valid positive stoichiometric support!
  let J : Finset S := Finset.univ.filter fun q => 0 < z_lim q
  have hJne : J.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hall0 : ∀ q : S, z_lim q = 0 := fun q => by
      have hge0 : 0 ≤ z_lim q := hz_lim_mem.1 q
      have hnot : ¬ (0 < z_lim q) := fun hpos => by
        have : q ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpos⟩
        simp [hemp] at this
      linarith
    have : ∑ q : S, z_lim q = 0 := Finset.sum_eq_zero fun q _ => hall0 q
    linarith [hz_sum1]
  have hJvalid : IsValidStoichSupport N J :=
    ⟨hJne, z_lim, hz_stoich, fun q hq => (Finset.mem_filter.mp hq).2, fun q hq => by
      have hge0 : 0 ≤ z_lim q := hz_lim_mem.1 q
      have hnot : ¬ (0 < z_lim q) := fun hpos => hq (Finset.mem_filter.mpr ⟨Finset.mem_univ q, hpos⟩)
      linarith⟩
  set z_min : ℝ := J.inf' hJne z_lim with hz_min_def
  have hz_min_pos : 0 < z_min := (Finset.lt_inf'_iff hJne).mpr fun q hq => (Finset.mem_filter.mp hq).2
  -- Eventually for all `q ∈ J`, `zs (φ k) q ≥ z_min / 2`, AND `1 / (φ k + 1) < z_min / 16`!
  have hev_z : ∀ᶠ k : ℕ in atTop, ∀ q ∈ J, z_min / 2 ≤ zs (φ k) q := by
    have hq : ∀ q : S, ∀ᶠ k : ℕ in atTop, q ∈ J → z_min / 2 ≤ zs (φ k) q := fun q => by
      by_cases hqm : q ∈ J
      · have hle : z_min ≤ z_lim q := Finset.inf'_le z_lim hqm
        exact ((tendsto_pi_nhds.mp hφ_tendsto q).eventually
          (Ici_mem_nhds (by linarith : z_min / 2 < z_lim q))).mono fun k hk _ => hk
      · exact Filter.Eventually.of_forall fun _ h => absurd h hqm
    exact (Filter.eventually_all.mpr hq).mono fun k hk q hq => hk q hq
  have hev_eps : ∀ᶠ k : ℕ in atTop, 1 / ((φ k : ℝ) + 1) < z_min / 16 :=
    ((tendsto_one_div_add_atTop_nhds_zero_nat).comp hφ_mono.tendsto_atTop).eventually
      (Iio_mem_nhds (by positivity))
  obtain ⟨k, hkz, hkeps⟩ := (hev_z.and hev_eps).exists
  obtain ⟨q, hqJ, hqlt⟩ := hbad (φ k) J hJvalid
  have h1 : z_min / 2 ≤ (xs (φ k) q : ℝ) / Ms (φ k) := hkz q hqJ
  have h2 : (z_min / 2) * Ms (φ k) ≤ (xs (φ k) q : ℝ) := (le_div_iff₀ (hMs_pos (φ k))).mp h1
  have hNpos : 0 < Ns (φ k) := by
    have hV : 0 < Vs (φ k) := by linarith [hVs (φ k), Nat.cast_nonneg (α := ℝ) (φ k)]
    have h1' : (1 : ℝ) ≤ (φ k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (φ k)]
    nlinarith [hNs (φ k)]
  have h3 : (z_min / 16) * Ns (φ k) ≤ (xs (φ k) q : ℝ) := by
    have := mul_le_mul_of_nonneg_left (hmass (φ k)) (show 0 ≤ z_min / 2 by positivity)
    linarith
  have h4 : (1 / ((φ k : ℝ) + 1)) * Ns (φ k) < (z_min / 16) * Ns (φ k) :=
    mul_lt_mul_of_pos_right hkeps hNpos
  linarith

/-- **Step G (Uniform short repeatable legal descent word).**
For any weakly reversible network `N` and anchor family `o V / V → xstar > 0`, there exist
uniform constants `R₀ ≥ 1`, `V₀ ≥ 1`, `η > 0`, `L_desc ≥ 1`, `M_desc ≥ 1`, `M_step ≥ 1`
such that for all `V ≥ V₀`, `N_mass ≥ R₀ * V`, and every reachable count `x` with
`∑ q, (x q : ℝ) ≥ N_mass / 8`, there exist `w : List N.R` (`w.length ≤ L_desc`) and nonzero
`u : S → ℕ` (`∀ q, u q ≤ M_desc`) supported on `{q | η * N_mass ≤ (x q : ℝ)}` such that for
any repetition count `k : ℕ` with `∀ q, 0 < u q → k * M_desc + L_desc * M_step ≤ x q`,
repeating `w` `k` times is genuinely fireable from `x` and lands at `fun q => x q - k * u q`. -/
theorem exists_uniform_descent_word (N : Network S) [Nonempty S] (hWR : N.WeaklyReversible)
    (κ : N.RateConstants)
    (o : ℝ → S → ℕ) (xstar : Concentration S) (hxstar : xstar.Positive)
    (ho : ∀ q, Tendsto (fun V : ℝ => (o V q : ℝ) / V) atTop (𝓝 (xstar q))) :
    ∃ (R₀ V₀ η : ℝ) (L_desc M_desc M_step : ℕ),
      1 ≤ R₀ ∧ 1 ≤ V₀ ∧ 0 < η ∧ 1 ≤ L_desc ∧ 1 ≤ M_desc ∧ 1 ≤ M_step ∧
      (∀ r q, (N.reaction r).source q ≤ M_step ∧ (N.reaction r).target q ≤ M_step) ∧
      ∀ (V N_mass : ℝ) (x : S → ℕ),
        V₀ ≤ V → R₀ * V ≤ N_mass →
        (N.jumpSystem κ).ReachPos (o V) x →
        N_mass / 8 ≤ ∑ q : S, (x q : ℝ) →
        ∃ (w : List N.R) (u : S → ℕ),
          w.length ≤ L_desc ∧
          (∃ q : S, 1 ≤ u q) ∧
          (∀ q : S, u q ≤ M_desc) ∧
          (∀ q : S, 0 < u q → η * N_mass ≤ (x q : ℝ)) ∧
          ∀ k : ℕ, (∀ q : S, 0 < u q → k * M_desc + L_desc * M_step ≤ x q) →
            FireableAll N (List.replicate k w).flatten x ∧
            applyWordAll N (List.replicate k w).flatten x = fun q => x q - k * u q := by
  classical
  -- 1. Stoichiometry bound `M_step`
  set M_step : ℕ := 1 + ∑ r : N.R, ∑ q : S, ((N.reaction r).source q + (N.reaction r).target q)
    with hM_step_def
  have hM_step1 : 1 ≤ M_step := by omega
  have hst_bd : ∀ r q, (N.reaction r).source q ≤ M_step ∧ (N.reaction r).target q ≤ M_step := fun r q => by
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
  -- 2. For every valid support `J`, precompute `(u_J, w_J, T_J, L_prep_J, L_rev_J)`
  have hJ_data : ∀ J : Finset S,
      ∃ (u_J : S → ℕ) (w_J : List N.R) (L_prep_J L_rev_J : ℕ),
        1 ≤ L_rev_J ∧
        (IsValidStoichSupport N J →
          (∀ q ∈ J, 1 ≤ u_J q) ∧ (∀ q ∉ J, u_J q = 0) ∧
          (∀ q : S, (w_J.map fun r => N.reactionVector r q).sum = -(u_J q : ℝ))) ∧
        (∀ u : S → ℕ,
          (∃ p : List N.R, FireableOn N Jᶜ p u ∧ ∀ q ∈ Jᶜ, w_J.length * M_step ≤ applyWordOn N Jᶜ p u q) →
          ∃ p : List N.R, p.length ≤ L_prep_J ∧ FireableOn N Jᶜ p u ∧
            ∀ q ∈ Jᶜ, w_J.length * M_step ≤ applyWordOn N Jᶜ p u q) ∧
        (∀ (p : List N.R) (u : S → ℕ), FireableOn N Jᶜ p u →
          ∃ p_rev : List N.R, p_rev.length ≤ p.length * L_rev_J ∧
            FireableOn N Jᶜ p_rev (applyWordOn N Jᶜ p u) ∧
            (∀ q ∈ Jᶜ, applyWordOn N Jᶜ p_rev (applyWordOn N Jᶜ p u) q = u q) ∧
            (∀ q : S, (p_rev.map fun r => N.reactionVector r q).sum =
              -(p.map fun r => N.reactionVector r q).sum)) := by
    intro J
    obtain ⟨L_rev_J, hL_rev1, hrev_J⟩ := exists_rev_word_on N hWR Jᶜ
    by_cases hval : IsValidStoichSupport N J
    · obtain ⟨c, u_J, huJ_pos, huJ_zero, hcu⟩ := exists_int_stoich_on_support N J hval.2
      obtain ⟨w_J, hw_J⟩ := exists_wr_neg_word N hWR c u_J hcu
      obtain ⟨L_prep_J, hprep_J⟩ := exists_uniform_prep_length N Jᶜ (w_J.length * M_step)
      exact ⟨u_J, w_J, L_prep_J, L_rev_J, hL_rev1, fun _ => ⟨huJ_pos, huJ_zero, hw_J⟩,
        hprep_J, hrev_J⟩
    · obtain ⟨L_prep_J, hprep_J⟩ := exists_uniform_prep_length N Jᶜ 0
      exact ⟨fun _ => 0, [], L_prep_J, L_rev_J, hL_rev1, fun h => absurd h hval,
        by simpa using hprep_J, hrev_J⟩
  choose u_of w_of L_prep_of L_rev_of hL_rev1 hJ_spec hprep_spec hrev_spec using hJ_data
  -- 3. Uniform maxima over all `J : Finset S`
  set L_desc : ℕ := 1 + Finset.univ.sup fun J : Finset S =>
    L_prep_of J + (w_of J).length + L_prep_of J * L_rev_of J with hL_desc_def
  set M_desc : ℕ := 1 + Finset.univ.sup fun J : Finset S =>
    Finset.univ.sup fun q : S => u_of J q with hM_desc_def
  set T_max : ℕ := Finset.univ.sup fun J : Finset S => (w_of J).length * M_step with hT_max_def
  -- 4. Compactness threshold `(R₀, V₀', η)` + anchor threshold `o V q ≥ T_max`
  obtain ⟨R₀, V₀', η, hR₀1, hV₀'1, hη_pos, hheavy⟩ :=
    exists_heavy_valid_support N κ o xstar ho
  have hev_anchor : ∀ᶠ V : ℝ in atTop, ∀ q : S, (T_max : ℝ) ≤ (o V q : ℝ) := by
    have hq : ∀ q : S, ∀ᶠ V : ℝ in atTop, (T_max : ℝ) ≤ (o V q : ℝ) := fun q => by
      have h1 : Tendsto (fun V : ℝ => ((o V q : ℝ) / V) * V) atTop atTop :=
        Tendsto.pos_mul_atTop (hxstar q) (ho q) tendsto_id
      filter_upwards [eventually_gt_atTop (0 : ℝ), h1.eventually (eventually_ge_atTop (T_max : ℝ))]
        with V hV hge
      rwa [div_mul_cancel₀ _ hV.ne'] at hge
    exact Filter.eventually_all.mpr hq
  obtain ⟨V_anc, hV_anc⟩ := eventually_atTop.mp hev_anchor
  set V₀ : ℝ := max V₀' (max 1 V_anc) with hV₀_def
  refine ⟨R₀, V₀, η, L_desc, M_desc, M_step, hR₀1, le_trans (le_max_left 1 V_anc) (le_max_right _ _),
    hη_pos, by omega, by omega, hM_step1, hst_bd, fun V N_mass x hV hN hreach hmass => ?_⟩
  have hV' : V₀' ≤ V := le_trans (le_max_left _ _) hV
  have hVo : ∀ q : S, T_max ≤ o V q := fun q => by
    have := hV_anc V (le_trans (le_trans (le_max_right 1 V_anc) (le_max_right _ _)) hV) q
    exact_mod_cast this
  -- 5. Obtain heavy valid support `J` for `x`
  obtain ⟨J, hJvalid, hJheavy⟩ := hheavy V N_mass x hV' hN hreach hmass
  obtain ⟨huJ_pos, huJ_zero, hw_J_sum⟩ := hJ_spec J hJvalid
  -- 6. Prepare `≥ (w_of J).length * M_step` on `Jᶜ` via legal path `x ⇝ o V`
  have hreach_back : (N.jumpSystem κ).ReachPos x (o V) := N.reachPos_symm κ hWR hreach
  -- Extract a fireable word from `x` to `o V` and project to `Jᶜ`
  have hex_p₀ : ∃ p₀ : List N.R, FireableOn N Jᶜ p₀ x ∧
      ∀ q ∈ Jᶜ, (w_of J).length * M_step ≤ applyWordOn N Jᶜ p₀ x q := by
    have hex_all : ∀ y : S → ℕ, (N.jumpSystem κ).ReachPos x y →
        ∃ w₀ : List N.R, FireableAll N w₀ x ∧ applyWordAll N w₀ x = y := by
      intro y hy
      induction hy with
      | refl => exact ⟨[], trivial, rfl⟩
      | @tail a b _ hab ih =>
          rcases ih with ⟨w₀, hfw₀, hres₀⟩
          rcases hab with ⟨r, hr, rfl⟩
          let r' : N.R := r
          have hen : N.Enabled a r' := (stochasticMassActionRate_pos_iff_enabled N κ a r').mp hr
          have hfire : N.fireCount a r' = N.jumpNextCount a r' := by
            funext q; rw [N.fireCount_of_enabled hen]; rfl
          have hhen : N.Enabled (applyWordAll N w₀ x) r' := hres₀.symm ▸ hen
          have happ : ∀ (w' : List N.R) (u : S → ℕ), FireableAll N w' u →
              N.Enabled (applyWordAll N w' u) r' →
              FireableAll N (w' ++ [r']) u ∧
                applyWordAll N (w' ++ [r']) u = N.fireCount (applyWordAll N w' u) r' := by
            intro w'; induction w' with
            | nil => intro u _ h'; exact ⟨⟨h', trivial⟩, rfl⟩
            | cons r₁ w₁ ih₁ =>
                intro u ⟨h1, h2⟩ h'; obtain ⟨ha, hb⟩ := ih₁ _ h2 h'; exact ⟨⟨h1, ha⟩, hb⟩
          obtain ⟨hfw', hres'⟩ := happ w₀ x hfw₀ hhen
          exact ⟨w₀ ++ [r'], hfw', by rw [hres', hres₀, hfire]; rfl⟩
    obtain ⟨w₀, hfw₀, hres₀⟩ := hex_all (o V) hreach_back
    obtain ⟨hfw₀J, hres₀J⟩ := fireableOn_of_fireableAll' N Jᶜ w₀ hfw₀
    refine ⟨w₀, hfw₀J, fun q hq => ?_⟩
    rw [hres₀J q hq, hres₀]
    have hTJ : (w_of J).length * M_step ≤ T_max :=
      Finset.le_sup (f := fun J' : Finset S => (w_of J').length * M_step) (Finset.mem_univ J)
    exact le_trans hTJ (hVo q)
  obtain ⟨p, hp_len, hp_fw, hp_ge⟩ := hprep_spec J x hex_p₀
  obtain ⟨p_rev, hprev_len, hprev_fw, hprev_res, hprev_sum⟩ := hrev_spec J p x hp_fw
  -- 7. Assemble the composite word `w = p ++ w_of J ++ p_rev`!
  let w : List N.R := p ++ w_of J ++ p_rev
  have hw_len : w.length ≤ L_desc := by
    have h1 : L_prep_of J + (w_of J).length + L_prep_of J * L_rev_of J ≤ L_desc := by
      have := Finset.le_sup
        (f := fun J' : Finset S => L_prep_of J' + (w_of J').length + L_prep_of J' * L_rev_of J')
        (Finset.mem_univ J)
      omega
    have h2 : p_rev.length ≤ L_prep_of J * L_rev_of J :=
      le_trans hprev_len (Nat.mul_le_mul_right _ hp_len)
    simp only [w, List.length_append]
    omega
  -- Verify `FireableOn N Jᶜ w x` and `applyWordOn N Jᶜ w x q = x q` for `q ∈ Jᶜ`!
  -- Wait: on `Jᶜ`, `w_of J` has net displacement `0` AND every `q ∈ Jᶜ` has stock `≥ (w_of J).length * M_step`
  -- after `p`, so `w_of J` is `Jᶜ`-fireable and leaves `Jᶜ` unchanged!
  have hwJ_on_Jc : FireableOn N Jᶜ (w_of J) (applyWordOn N Jᶜ p x) ∧
      ∀ q ∈ Jᶜ, applyWordOn N Jᶜ (w_of J) (applyWordOn N Jᶜ p x) q = applyWordOn N Jᶜ p x q := by
    -- Lift `applyWordOn N Jᶜ p x` by setting coordinates outside `Jᶜ` to `(w_of J).length * M_step`
    let u_big : S → ℕ := fun q => if q ∈ Jᶜ then applyWordOn N Jᶜ p x q else (w_of J).length * M_step
    have hbig : ∀ q : S, (w_of J).length * M_step ≤ u_big q := fun q => by
      dsimp [u_big]; split_ifs with hq
      · exact hp_ge q hq
      · exact le_rfl
    have hfw_big : FireableAll N (w_of J) u_big :=
      fireableAll_of_large N M_step (fun r q => (hst_bd r q).1) (w_of J) u_big hbig
    have hsub_big : ∀ q ∈ Jᶜ, applyWordAll N (w_of J) u_big q = u_big q := fun q hq => by
      have h1 := applyWordAll_cast_sub N (w_of J) u_big hfw_big q
      rw [hw_J_sum q, huJ_zero q (Finset.mem_compl.mp hq), Nat.cast_zero, neg_zero] at h1
      have h2 : (applyWordAll N (w_of J) u_big q : ℝ) = (u_big q : ℝ) := by linarith
      exact_mod_cast h2
    obtain ⟨hfw_bigJ, hres_bigJ⟩ := fireableOn_of_fireableAll' N Jᶜ (w_of J) hfw_big
    have hag_u : ∀ q ∈ Jᶜ, u_big q = applyWordOn N Jᶜ p x q := fun q hq => by
      dsimp [u_big]; rw [ite_eq_left hq]
    obtain ⟨hiff, heq⟩ := fireableOn_congr N Jᶜ (w_of J) hag_u
    refine ⟨hiff.mp hfw_bigJ, fun q hq => ?_⟩
    rw [← heq q hq, hres_bigJ q hq, hsub_big q hq, hag_u q hq]
  have hw_on_Jc : FireableOn N Jᶜ w x ∧ ∀ q ∈ Jᶜ, applyWordOn N Jᶜ w x q = x q := by
    obtain ⟨hfw12, hres12⟩ := fireableOn_append N Jᶜ p (w_of J) x hp_fw hwJ_on_Jc.1
    have hag12 : ∀ q ∈ Jᶜ, applyWordOn N Jᶜ (p ++ w_of J) x q = applyWordOn N Jᶜ p x q := fun q hq => by
      rw [hres12, hwJ_on_Jc.2 q hq]
    obtain ⟨hiff3, heq3⟩ := fireableOn_congr N Jᶜ p_rev hag12
    obtain ⟨hfw_all, hres_all⟩ := fireableOn_append N Jᶜ (p ++ w_of J) p_rev x hfw12 (hiff3.mpr hprev_fw)
    refine ⟨hfw_all, fun q hq => ?_⟩
    rw [hres_all, heq3 q hq, hprev_res q hq]
  have hw_sum : ∀ q : S, (w.map fun r => N.reactionVector r q).sum = -(u_of J q : ℝ) := by
    intro q
    simp only [w, List.map_append, List.sum_append, hw_J_sum q, hprev_sum q]
    ring
  have huJ_le : ∀ q : S, u_of J q ≤ M_desc := fun q => by
    have h1 : u_of J q ≤ Finset.univ.sup fun q' : S => u_of J q' :=
      Finset.le_sup (f := fun q' : S => u_of J q') (Finset.mem_univ q)
    have h2 : (Finset.univ.sup fun q' : S => u_of J q') ≤ M_desc := by
      have := Finset.le_sup (f := fun J' : Finset S => Finset.univ.sup fun q' : S => u_of J' q')
        (Finset.mem_univ J)
      omega
    omega
  refine ⟨w, u_of J, hw_len, ?_, huJ_le, ?_, ?_⟩
  · obtain ⟨q₀, hq₀⟩ := hJvalid.1
    exact ⟨q₀, huJ_pos q₀ hq₀⟩
  · intro q hqpos
    have hqJ : q ∈ J := by
      by_contra hnot; have := huJ_zero q hnot; omega
    exact hJheavy q hqJ
  · -- Induction on `k` repetitions of `w`!
    intro k hk
    have hind : ∀ j : ℕ, j ≤ k →
        FireableAll N (List.replicate j w).flatten x ∧
        applyWordAll N (List.replicate j w).flatten x = fun q => x q - j * u_of J q := by
      intro j
      induction j with
      | zero => intro _; exact ⟨trivial, by funext q; simp [applyWordAll]⟩
      | succ j ih =>
          intro hj1
          obtain ⟨hfw_j, hres_j⟩ := ih (Nat.le_of_succ_le hj1)
          set xj : S → ℕ := fun q => x q - j * u_of J q with hxj_def
          -- `xj` agrees with `x` on `Jᶜ`!
          have hxj_Jc : ∀ q ∈ Jᶜ, xj q = x q := fun q hq => by
            dsimp [xj]; rw [huJ_zero q (Finset.mem_compl.mp hq)]; omega
          obtain ⟨hiff_xj, _⟩ := fireableOn_congr N Jᶜ w hxj_Jc
          have hfw_xj_Jc : FireableOn N Jᶜ w xj := hiff_xj.mpr hw_on_Jc.1
          -- On `J`, `xj q ≥ w.length * M_step`!
          have hxj_large : ∀ q ∉ Jᶜ, w.length * M_step ≤ xj q := fun q hq => by
            have hqJ : q ∈ J := by simpa using hq
            have hqpos : 0 < u_of J q := huJ_pos q hqJ
            have hxk := hk q hqpos
            have h1 : j * u_of J q ≤ j * M_desc := Nat.mul_le_mul_left j (huJ_le q)
            have h2 : w.length * M_step ≤ L_desc * M_step := Nat.mul_le_mul_right M_step hw_len
            have h3 : j * M_desc ≤ k * M_desc := Nat.mul_le_mul_right M_desc (Nat.le_of_succ_le hj1)
            dsimp [xj]
            omega
          obtain ⟨hfw_step, _⟩ := fireableAll_of_fireableOn_and_large N Jᶜ M_step
            (fun r q => (hst_bd r q).1) w xj hfw_xj_Jc hxj_large
          have hres_step : applyWordAll N w xj = fun q => x q - (j + 1) * u_of J q := by
            funext q
            have hsub := applyWordAll_cast_sub N w xj hfw_step q
            rw [hw_sum q] at hsub
            have hge : u_of J q ≤ xj q := by
              by_cases hqJ : q ∈ J
              · have hxk := hk q (huJ_pos q hqJ)
                have h1 : (j + 1) * u_of J q ≤ (j + 1) * M_desc :=
                  Nat.mul_le_mul_left (j + 1) (huJ_le q)
                have h2 : (j + 1) * M_desc ≤ k * M_desc := Nat.mul_le_mul_right M_desc hj1
                have h3 : (j + 1) * u_of J q = j * u_of J q + u_of J q := by ring
                dsimp [xj]; omega
              · rw [huJ_zero q hqJ]; exact Nat.zero_le _
            have hcast : ((xj q - u_of J q : ℕ) : ℝ) = (xj q : ℝ) - (u_of J q : ℝ) :=
              Nat.cast_sub hge
            have heqN : applyWordAll N w xj q = xj q - u_of J q := by
              have : (applyWordAll N w xj q : ℝ) = ((xj q - u_of J q : ℕ) : ℝ) := by linarith
              exact_mod_cast this
            rw [heqN]
            dsimp [xj]
            have : (j + 1) * u_of J q = j * u_of J q + u_of J q := by ring
            omega
          -- Concatenate `(List.replicate j w).flatten ++ w` = `(List.replicate (j+1) w).flatten`
          have hrep_eq : (List.replicate (j + 1) w).flatten = (List.replicate j w).flatten ++ w := by
            rw [List.replicate_succ', List.flatten_append, List.flatten_singleton]
          rw [hrep_eq]
          have hfw_step' : FireableAll N w (applyWordAll N (List.replicate j w).flatten x) := by
            rw [hres_j]; exact hfw_step
          obtain ⟨hfw_all, hres_all⟩ := fireableAll_append N (List.replicate j w).flatten w x hfw_j hfw_step'
          exact ⟨hfw_all, by rw [hres_all, hres_j, hres_step]⟩
    exact hind k le_rfl

end CRNT.Network.StationaryPermanence
