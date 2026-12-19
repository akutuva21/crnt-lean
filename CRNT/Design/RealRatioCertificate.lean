import CRNT.Design.PositiveFactor
import CRNT.Algebra.SteadyStateIdeal
import CRNT.Dynamics.DissipationBound

/-!
# Real radical certificates for positive steady states

Adjoin one inverse square root per coordinate. This converts positivity into
polynomial equations without adding boundary solutions. Soundness is direct.
The converse is relative to the real Nullstellensatz, stated as a hypothesis.
-/

namespace CRNT.RatioClosure.RealCertificate

open MvPolynomial
noncomputable section

variable {T : Type}

/-- Finite polynomial identity, with unrestricted polynomial multipliers. -/
def Certificate {U I : Type} [Fintype I] (F : I → MvPolynomial U ℝ)
    (p : MvPolynomial U ℝ) : Prop :=
  ∃ (m k : ℕ) (g : Fin k → MvPolynomial U ℝ) (q : I → MvPolynomial U ℝ),
    (p ^ m) ^ 2 + ∑ i, g i ^ 2 = ∑ i, q i * F i

/-- The external real Nullstellensatz in finite-generator form. -/
def RealNullstellensatz (U I : Type) [Fintype I] : Prop :=
  ∀ (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ),
    (∀ x : U → ℝ, (∀ i, eval x (F i) = 0) → eval x p = 0) → Certificate F p

theorem Certificate.sound {U I : Type} [Fintype I] {F : I → MvPolynomial U ℝ}
    {p : MvPolynomial U ℝ} (h : Certificate F p) (x : U → ℝ)
    (hx : ∀ i, eval x (F i) = 0) : eval x p = 0 := by
  obtain ⟨m,k,g,q,he⟩ := h
  have e := congrArg (eval x) he
  simp only [map_add, map_pow, map_sum, map_mul, hx, mul_zero, Finset.sum_const_zero] at e
  by_contra hn
  exact (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (pow_ne_zero m hn))
    (Finset.sum_nonneg fun i _ => sq_nonneg (eval x (g i))))) e

/-- A smaller witness on the positive orthant can avoid auxiliary variables.
At a steady pair the balance combination on the right evaluates to zero. -/
theorem weighted {a b p r : ℝ} (m : ℕ) (hp : 0 < p) (hr : 0 ≤ r)
    (he : p * ((a - b) ^ m) ^ 2 + r = 0) : a = b := by
  by_contra hn
  exact (ne_of_gt (add_pos_of_pos_of_nonneg
    (mul_pos hp (sq_pos_of_ne_zero (pow_ne_zero m (sub_ne_zero.mpr hn)))) hr)) he

def liftSystem (F : T → MvPolynomial T ℝ) : T ⊕ T → MvPolynomial (T ⊕ T) ℝ
  | .inl i => rename Sum.inl (F i)
  | .inr i => X (.inl i) * X (.inr i) ^ 2 - 1

theorem lift_iff (F : T → MvPolynomial T ℝ) (p : MvPolynomial T ℝ) :
    (∀ x : T → ℝ, (∀ i, 0 < x i) → (∀ i, eval x (F i) = 0) → eval x p = 0) ↔
    (∀ u : T ⊕ T → ℝ, (∀ i, eval u (liftSystem F i) = 0) →
      eval u (rename Sum.inl p) = 0) := by
  constructor
  · intro h u hu
    rw [eval_rename]
    apply h
    · intro i
      have e := hu (.inr i)
      simp only [liftSystem, map_sub, map_mul, map_pow, eval_X, map_one, sub_eq_zero] at e
      change 0 < u (.inl i)
      by_contra! hn
      exact one_pos.not_ge (e ▸ mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg (u (.inr i))))
    · intro i
      simpa only [liftSystem, eval_rename] using hu (.inl i)
  · intro h x hx hf
    let u : T ⊕ T → ℝ := Sum.elim x (fun i => (Real.sqrt (x i))⁻¹)
    have he : ∀ i, eval u (liftSystem F i) = 0 := by
      rintro (i|i)
      · rw [liftSystem, eval_rename]
        exact hf i
      · simp [liftSystem, u, inv_pow, Real.sq_sqrt (hx i).le, (hx i).ne']
    have e := h u he
    rw [eval_rename] at e
    exact e

variable {S : Type} [Fintype S] [DecidableEq S] (N : Network S) (κ : N.RateConstants)

def balances (i : Bool × S) : MvPolynomial (Bool × S) ℝ :=
  rename (Prod.mk i.1) (N.steadyStatePolynomial κ i.2)

def cross (a b : Complex S) : MvPolynomial (Bool × S) ℝ :=
  let M := fun t : Bool => fun c : Complex S =>
    rename (Prod.mk t) (Network.complexMonomialPolynomial c)
  M false a * M true b - M true a * M false b

/-- The real zero set of the lifted equations projects exactly to pairs of
positive steady states. No reference or proposed ratio value occurs. -/
theorem cross_iff (a b : Complex S) :
    (∀ u, (∀ i, eval u (liftSystem (balances N κ) i) = 0) →
      eval u (rename Sum.inl (cross a b)) = 0) ↔
    ¬ ∃ x z : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x ∧
      z.Positive ∧ N.IsMassActionSteadyState κ z ∧
      a.massActionMonomial x * b.massActionMonomial z ≠
      a.massActionMonomial z * b.massActionMonomial x := by
  rw [← lift_iff]
  simp only [balances, cross, eval_rename, Network.eval_steadyStatePolynomial,
    map_sub, map_mul, Network.eval_complexMonomialPolynomial, sub_eq_zero]
  constructor
  · rintro h ⟨x,z,hx,hs,hz,ht,hn⟩
    let w : Bool × S → ℝ := fun i => if i.1 then z i.2 else x i.2
    apply hn
    apply h w
    · rintro ⟨(_|_),s⟩
      · exact hx s
      · exact hz s
    · rintro ⟨(_|_),s⟩
      · exact hs s
      · exact ht s
  · intro h w hw hf
    by_contra hn
    exact h ⟨w ∘ Prod.mk false, w ∘ Prod.mk true, fun s => hw (false,s),
      fun s => hf (false,s), fun s => hw (true,s), fun s => hf (true,s), hn⟩

/-- A certificate with target one excludes the entire positive locus. -/
theorem infeasible (h : Certificate (liftSystem (N.steadyStatePolynomial κ)) 1) :
    ¬ ∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x := by
  rintro ⟨x,hx,hs⟩
  have ht := (lift_iff (N.steadyStatePolynomial κ) 1).mpr
    (by simpa only [map_one] using h.sound) x hx
    (fun i => by rw [N.eval_steadyStatePolynomial]; exact hs i)
  exact one_ne_zero (by simpa only [map_one] using ht)

theorem infeasible_complete (h : RealNullstellensatz (S ⊕ S) (S ⊕ S))
    (hn : ¬ ∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x) :
    Certificate (liftSystem (N.steadyStatePolynomial κ)) 1 := by
  apply h
  rw [← map_one (rename (R := ℝ) (Sum.inl : S → S ⊕ S))]
  apply (lift_iff _ _).mp
  intro x hx hf
  exact (hn ⟨x,hx,fun i => by rw [← N.eval_steadyStatePolynomial]; exact hf i⟩).elim

def RatioCert (a b : Complex S) :=
  Certificate (liftSystem (balances N κ)) (rename Sum.inl (cross a b))

def Feasible := ∃ x : Concentration S, x.Positive ∧ N.IsMassActionSteadyState κ x

def Fixed (a b : Complex S) := ∃ c : ℝ, 0 < c ∧ ∀ x : Concentration S,
  x.Positive → N.IsMassActionSteadyState κ x →
    a.massActionMonomial x = c * b.massActionMonomial x

theorem of_cross (a b : Complex S) (hf : Feasible N κ)
    (h : ∀ x z : Concentration S, x.Positive → z.Positive →
      N.IsMassActionSteadyState κ x → N.IsMassActionSteadyState κ z →
      a.massActionMonomial x * b.massActionMonomial z =
      a.massActionMonomial z * b.massActionMonomial x) :
    Feasible N κ ∧ Fixed N κ a b := by
  apply (Affine.pinned_iff_no_counterexample N κ a b).mpr
  refine ⟨hf, ?_⟩
  rintro ⟨x,z,hx,hs,hz,ht,hn⟩
  exact hn (h x z hx hz hs ht)

/-- A rational sign bracket proves existence even for irrational roots. -/
theorem bracket (M : Network (Fin 1)) (r : M.RateConstants) (l u : ℝ)
    (hl : 0 < l) (hu : l ≤ u)
    (hs : M.massActionVectorField r ![l] 0 * M.massActionVectorField r ![u] 0 ≤ 0) :
    Feasible M r := by
  let f := fun t : ℝ => M.massActionVectorField r ![t] 0
  have hc : Continuous f := (continuous_apply _).comp
    ((M.continuous_massActionVectorField r).comp (continuous_pi fun i => by
      fin_cases i
      exact continuous_id))
  change f l * f u ≤ 0 at hs
  have he : (0 : ℝ) ∈ f '' Set.Icc l u := by
    rcases mul_nonpos_iff.mp hs with h|h
    · exact intermediate_value_Icc' hu hc.continuousOn ⟨h.2,h.1⟩
    · exact intermediate_value_Icc hu hc.continuousOn h
  obtain ⟨t,ht,hf⟩ := he
  refine ⟨![t],fun i => ?_,fun i => ?_⟩
  · fin_cases i
    exact hl.trans_le ht.1
  · fin_cases i
    exact hf

theorem sound (a b : Complex S) (hf : Feasible N κ) (hc : RatioCert N κ a b) :
    Fixed N κ a b :=
  ((Affine.pinned_iff_no_counterexample N κ a b).mpr
    ⟨hf, (cross_iff N κ a b).mp (Certificate.sound hc)⟩).2

theorem complete (a b : Complex S)
    (h : RealNullstellensatz ((Bool × S) ⊕ (Bool × S)) ((Bool × S) ⊕ (Bool × S))) :
    (Feasible N κ ∧ Fixed N κ a b) ↔ (Feasible N κ ∧ RatioCert N κ a b) := by
  refine ⟨fun hp => ⟨hp.1, h _ _ ((cross_iff N κ a b).mpr ?_)⟩,
    fun ⟨hf,hc⟩ => ⟨hf,sound N κ a b hf hc⟩⟩
  exact ((Affine.pinned_iff_no_counterexample N κ a b).mp hp).2

/-- Relative to the two instances of the real Nullstellensatz, no witness is
needed in the criterion. The negative condition is absence of *any* refutation,
which cannot be inferred from a bounded search failure. -/
theorem certificate_iff (a b : Complex S)
    (h₁ : RealNullstellensatz (S ⊕ S) (S ⊕ S))
    (h₂ : RealNullstellensatz ((Bool × S) ⊕ (Bool × S)) ((Bool × S) ⊕ (Bool × S))) :
    (Feasible N κ ∧ Fixed N κ a b) ↔
      ((¬ Certificate (liftSystem (N.steadyStatePolynomial κ)) 1) ∧ RatioCert N κ a b) := by
  rw [complete N κ a b h₂]
  exact and_congr_left' ⟨fun hf hc => infeasible N κ hc hf,
    fun hn => Classical.byContradiction fun h => hn (infeasible_complete N κ h₁ h)⟩

end
end CRNT.RatioClosure.RealCertificate
