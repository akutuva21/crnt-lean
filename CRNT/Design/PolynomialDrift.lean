import CRNT.Stochastic.StationaryPermanence.AnchoredLaw
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Polynomial tests for the ODE and the volume-scaled count generator

Both the falling factorial rates and the polynomial jump differences have
continuous remainders in the concentrations and reciprocal volume. This
gives a uniform first-order bound on any compact set, including its boundary.
-/

noncomputable section
namespace CRNT.Dynamical
open MvPolynomial Set
variable {S : Type} [Fintype S] [DecidableEq S]

def slope (p : MvPolynomial S ℝ) (x v : Concentration S) : ℝ :=
  ∑ i, eval x (pderiv i p) * v i

omit [DecidableEq S] in
theorem slope_add (p q : MvPolynomial S ℝ) (x v : Concentration S) :
    slope (p + q) x v = slope p x v + slope q x v := by
  simp [slope, add_mul, Finset.sum_add_distrib]

theorem slope_mul_X (p : MvPolynomial S ℝ) (i : S) (x v : Concentration S) :
    slope (p * X i) x v = slope p x v * x i + eval x p * v i := by
  unfold slope
  simp only [pderiv_mul, map_add, map_mul, eval_X, add_mul, Finset.sum_add_distrib,
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun j _ => by ring
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne (Ne.symm hj)]
    · simp

theorem along (p : MvPolynomial S ℝ) {x : ℝ → Concentration S}
    {v : Concentration S} {t : ℝ} (hx : HasDerivAt x v t) :
    HasDerivAt (fun u => eval (x u) p) (slope p (x t) v) t := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa [slope] using hasDerivAt_const t a
  | add p q hp hq => simpa only [map_add, slope_add] using hp.fun_add hq
  | mul_X p i hp =>
    simpa only [map_mul, eval_X, slope_mul_X] using hp.fun_mul (hasDerivAt_pi.mp hx i)

private theorem expansion (p : MvPolynomial S ℝ) (v : Concentration S) :
    ∃ E : Concentration S × ℝ → ℝ, Continuous E ∧ ∀ x : Concentration S, ∀ t : ℝ,
      eval (x + t • v) p - eval x p = t * (slope p x v + t * E (x,t)) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨fun _ => 0, continuous_const, by simp [slope]⟩
  | add p q hp hq =>
    obtain ⟨E,hE,e⟩ := hp
    obtain ⟨F,hF,f⟩ := hq
    refine ⟨fun z => E z + F z, hE.add hF, fun x t => ?_⟩
    rw [map_add, map_add, slope_add]
    linear_combination e x t + f x t
  | mul_X p i hp =>
    obtain ⟨E,hE,e⟩ := hp
    refine ⟨fun z => E z * (z.1 i + z.2 * v i) + slope p z.1 v * v i, ?_, fun x t => ?_⟩
    · have hs : Continuous (fun x => slope p x v) :=
        continuous_finsetSum _ fun j _ => (MvPolynomial.continuous_eval _).mul continuous_const
      exact (hE.mul (((continuous_apply i).comp continuous_fst).add
        (continuous_snd.mul continuous_const))).add ((hs.comp continuous_fst).mul continuous_const)
    simp only [map_mul, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, slope_mul_X]
    linear_combination (x i + t * v i) * e x t

private theorem productExpansion {ι A : Type} [TopologicalSpace A] (s : Finset ι)
    (f : ι → A × ℝ → ℝ) (g : ι → A → ℝ) (hg : ∀ i, Continuous (g i))
    (he : ∀ i, ∃ E : A × ℝ → ℝ, Continuous E ∧ ∀ z, f i z = g i z.1 + z.2 * E z) :
    ∃ E : A × ℝ → ℝ, Continuous E ∧ ∀ z,
      ∏ i ∈ s, f i z = (∏ i ∈ s, g i z.1) + z.2 * E z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, continuous_const, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨E,hE,e⟩ := ih
    obtain ⟨F,hF,b⟩ := he i
    refine ⟨fun z => (g i z.1 + z.2 * F z) * E z + F z * ∏ j ∈ s, g j z.1,
      (((hg i).comp continuous_fst).add (continuous_snd.mul hF) |>.mul hE).add
        (hF.mul ((continuous_finsetProd s fun j _ => hg j).comp continuous_fst)), fun z => ?_⟩
    rw [Finset.prod_insert hi, Finset.prod_insert hi, e, b]
    ring

def density (V : ℝ) (n : S → ℕ) : Concentration S := fun i => n i / V

variable (N : Network S) (k : N.RateConstants)

private theorem rateExpansion (r : N.R) :
    ∃ E : Concentration S × ℝ → ℝ, Continuous E ∧ ∀ (n : S → ℕ) (V : ℝ),
      N.densRate k V r n = N.massActionRate k r (density V n) + V⁻¹ * E (density V n,V⁻¹) := by
  let a := (N.reaction r).source
  let f := fun (i : S) (z : Concentration S × ℝ) =>
    ∏ j ∈ Finset.range (a i), (z.1 i - j * z.2)
  have he : ∀ i, ∃ E : Concentration S × ℝ → ℝ, Continuous E ∧ ∀ z,
      f i z = z.1 i ^ a i + z.2 * E z := by
    intro i
    obtain ⟨E,hE,e⟩ := productExpansion (Finset.range (a i))
      (fun j (z : Concentration S × ℝ) => z.1 i - j * z.2) (fun _ x => x i)
      (fun _ => continuous_apply i) (fun j => ⟨fun _ => -(j : ℝ), continuous_const, by intro; ring⟩)
    exact ⟨E,hE,fun z => by simpa [f] using e z⟩
  obtain ⟨E,hE,e⟩ := productExpansion Finset.univ f (fun i x => x i ^ a i)
    (fun i => (continuous_apply i).pow _) he
  refine ⟨fun z => k.k r * E z, continuous_const.mul hE, fun n V => ?_⟩
  have hf : ∀ i, ((n i).descFactorial (a i) : ℝ) / V ^ a i = f i (density V n,V⁻¹) := by
    intro i
    rw [cast_descFactorial_eq_prod]
    simp only [f, density, ← div_eq_mul_inv, ← sub_div, Finset.prod_div_distrib,
      Finset.prod_const, Finset.card_range]
  change k.k r * (∏ i, ((n i).descFactorial (a i) : ℝ) / V ^ a i) =
    k.k r * (∏ i, density V n i ^ a i) + _
  simp_rw [hf]
  rw [e]
  ring

def drift (p : MvPolynomial S ℝ) (x : Concentration S) : ℝ :=
  slope p x (N.massActionVectorField k x)

theorem drift_sum (p : MvPolynomial S ℝ) (x : Concentration S) :
    drift N k p x = ∑ r, N.massActionRate k r x * slope p x (N.reactionVector r) := by
  simp only [drift, slope, Network.massActionVectorField_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ => by ring

theorem generatorExpansion (p : MvPolynomial S ℝ) :
    ∃ E : Concentration S × ℝ → ℝ, Continuous E ∧ ∀ (n : S → ℕ) {V : ℝ} (hV : 0 < V),
      N.observableGenerator (N.volumeScale k V hV) (fun m => eval (density V m) p) n =
        drift N k p (density V n) + V⁻¹ * E (density V n,V⁻¹) := by
  choose A hA ha using rateExpansion N k
  choose B hB hb using fun r => expansion p (N.reactionVector r)
  refine ⟨fun z => ∑ r, (A r z * slope p z.1 (N.reactionVector r) +
    (N.massActionRate k r z.1 + z.2 * A r z) * B r z), ?_, fun n V hV => ?_⟩
  · apply continuous_finsetSum
    intro r _
    have hs : Continuous (fun x => slope p x (N.reactionVector r)) :=
      continuous_finsetSum _ fun i _ => (MvPolynomial.continuous_eval _).mul continuous_const
    have hr : Continuous (N.massActionRate k r) := by
      unfold Network.massActionRate Complex.massActionMonomial
      fun_prop
    exact ((hA r).mul (hs.comp continuous_fst)).add
      (((hr.comp continuous_fst).add (continuous_snd.mul (hA r))).mul (hB r))
  rw [Network.observableGenerator, drift_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Network.stochasticRate_volumeScale N k hV]
  have hj : N.densRate k V r n * (eval (density V (N.fireCount n r)) p - eval (density V n) p) =
      N.densRate k V r n * (eval (density V n + V⁻¹ • N.reactionVector r) p - eval (density V n) p) := by
    by_cases hen : N.Enabled n r
    · have he : density V (N.fireCount n r) = density V n + V⁻¹ • N.reactionVector r := by
        funext i
        rw [N.fireCount_of_enabled hen]
        simp only [density, Nat.cast_add, Nat.cast_sub (hen i), Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, Network.reactionVector_apply]
        ring
      rw [he]
    · rw [N.densRate_eq_zero_of_not_enabled k V hen, zero_mul, zero_mul]
  rw [mul_assoc, hj, hb, ha]
  simp only
  field_simp
  ring

end CRNT.Dynamical
