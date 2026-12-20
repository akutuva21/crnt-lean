import CRNT.Design.RealRatioCertificate
import Mathlib.Algebra.Ring.SumsOfSquares

/-!
# Separation by real prime ideals

A failed real radical membership gives a real prime ideal containing the
equations and avoiding the target. No transfer theorem is needed for this step.
-/

namespace CRNT.RatioClosure.RealCertificate
open MvPolynomial

variable {R : Type} [CommRing R]

/-- Closure under extracting any summand from a vanishing sum of squares. -/
def RealIdeal (J : Ideal R) : Prop :=
  ∀ a s : R, IsSumSq s → a ^ 2 + s ∈ J → a ∈ J

private theorem squares (a : R) : IsSumSq (a ^ 2) := by
  rw [sq]
  exact IsSumSq.mul_self a

/-- The possible left sides of certificates form a multiplicative system. -/
def tests (p : R) : Submonoid R where
  carrier := {x | ∃ (m : ℕ) (s : R), IsSumSq s ∧ x = (p ^ m) ^ 2 + s}
  one_mem' := ⟨0,0,.zero,by simp⟩
  mul_mem' := by
    rintro _ _ ⟨m,s,hs,rfl⟩ ⟨n,t,ht,rfl⟩
    refine ⟨m+n,_, (((squares (p ^ m)).mul ht).add (hs.mul (squares (p ^ n)))).add
      (hs.mul ht), ?_⟩
    rw [pow_add]
    ring

theorem separate (J : Ideal R) (p : R) (hd : Disjoint (J : Set R) (tests p : Set R)) :
    ∃ P : Ideal R, P.IsPrime ∧ RealIdeal P ∧ J ≤ P ∧ p ∉ P := by
  have ⟨P,hJP,hP⟩ := zorn_le_nonempty₀
    {K : Ideal R | Disjoint (K : Set R) (tests p : Set R)}
    (fun c hc hc' x hx => ?_) J hd
  · have hdis : Disjoint (P : Set R) (tests p : Set R) := hP.1
    refine ⟨P, Ideal.isPrime_of_maximally_disjoint P _ hdis
      (fun _ => hP.not_prop_of_gt), ?_, hJP, ?_⟩
    · intro a s hs ha
      by_contra hn
      have hlt : P < P ⊔ Ideal.span {a} :=
        lt_of_le_of_ne le_sup_left fun he => hn (he.symm ▸
          (show a ∈ P ⊔ Ideal.span {a} from
            (show Ideal.span {a} ≤ P ⊔ Ideal.span {a} from le_sup_right)
              (Ideal.subset_span (Set.mem_singleton a))))
      have hnd : ¬ Disjoint ((P ⊔ Ideal.span {a} : Ideal R) : Set R) (tests p : Set R) :=
        hP.not_prop_of_gt hlt
      obtain ⟨u,hu,hu'⟩ := Set.not_disjoint_iff.mp hnd
      obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp hu
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hw
      have hmem : u*u + b^2*s ∈ P := by
        rw [← he, show (v + a*b)*(v + a*b) + b^2*s =
          (v+2*a*b)*v + b^2*(a^2+s) by ring]
        exact P.add_mem (P.mul_mem_left _ hv) (P.mul_mem_left _ ha)
      apply Set.disjoint_left.mp hdis hmem
      obtain ⟨m,t,ht,he'⟩ := (tests p).mul_mem hu' hu'
      exact ⟨m,_,ht.add ((squares b).mul hs), by rw [he',add_assoc]⟩
    · intro hp
      apply Set.disjoint_left.mp hdis (P.mul_mem_left p hp)
      exact ⟨1,0,.zero,by simp [sq]⟩
  · have : Nonempty c := ⟨⟨x,hx⟩⟩
    refine ⟨sSup c, Set.disjoint_left.mpr fun a ha => ?_, fun _ => le_sSup⟩
    obtain ⟨Q,hQ⟩ := (Submodule.mem_iSup_of_directed _ hc'.directed).mp
      (sSup_eq_iSup' c ▸ ha)
    exact Set.disjoint_left.mp (hc Q.2) hQ

private theorem as_sum {s : R} (h : IsSumSq s) :
    ∃ (k : ℕ) (g : Fin k → R), s = ∑ i, g i ^ 2 := by
  induction h with
  | zero => exact ⟨0,fun _ => 0,by simp⟩
  | sq_add a _ ih =>
    obtain ⟨k,g,rfl⟩ := ih
    exact ⟨k+1,Fin.cons a g,by simp [Fin.sum_univ_succ,sq]⟩

variable {U I : Type} [Fintype I] (F : I → MvPolynomial U ℝ) (p : MvPolynomial U ℝ)

theorem certificate_iff_mem :
    Certificate F p ↔ ¬ Disjoint (Ideal.span (Set.range F) : Set (MvPolynomial U ℝ))
      (tests p : Set (MvPolynomial U ℝ)) := by
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨m,k,g,q,h⟩
    exact ⟨_, Ideal.mem_span_range_iff_exists_fun.mpr ⟨q,h.symm⟩,
      m,_,IsSumSq.sum_sq Finset.univ g,rfl⟩
  · rintro ⟨_,h,m,s,hs,rfl⟩
    obtain ⟨k,g,rfl⟩ := as_sum hs
    obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp h
    exact ⟨m,k,g,q,hq.symm⟩

/-- The real radical is exactly the intersection of the real primes. -/
theorem real_prime_iff :
    Certificate F p ↔ ∀ P : Ideal (MvPolynomial U ℝ), P.IsPrime → RealIdeal P →
      Ideal.span (Set.range F) ≤ P → p ∈ P := by
  constructor
  · rintro ⟨m,k,g,q,h⟩ P hp hr hle
    have hm : p^m ∈ P := hr _ _ (IsSumSq.sum_sq Finset.univ g)
      (hle (Ideal.mem_span_range_iff_exists_fun.mpr ⟨q,h.symm⟩))
    exact hp.mem_of_pow_mem m hm
  · intro h
    rw [certificate_iff_mem]
    intro hd
    obtain ⟨P,hp,hr,hle,hn⟩ := separate _ _ hd
    exact hn (h P hp hr hle)

end CRNT.RatioClosure.RealCertificate
