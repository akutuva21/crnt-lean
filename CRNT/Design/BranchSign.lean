import CRNT.Design.BranchSpecialization

/-!
# Sign changes persist away from denominators

A single strict sign change at a real parameter point suffices, even when
some denominator vanishes there. Move along a line in parameter space.
-/

namespace CRNT.RatioClosure.RealCertificate
open Polynomial
noncomputable section

variable {R : Type} [CommRing R] [Algebra ℝ R]

/-- One specialization and two real test values, with no guard conditions. -/
def SignChange (P : R[X]) : Prop :=
  ∃ (φ : R →ₐ[ℝ] ℝ) (u v : ℝ), aevalTower φ u P < 0 ∧ 0 < aevalTower φ v P

private theorem line {V : Type} (e : MvPolynomial V ℝ ≃ₐ[ℝ] R)
    (φ ψ : R →ₐ[ℝ] ℝ) :
    ∃ L : R →ₐ[ℝ] ℝ[X], (aeval (0 : ℝ)).comp L = φ ∧ (aeval (1 : ℝ)).comp L = ψ := by
  let g : MvPolynomial V ℝ →ₐ[ℝ] ℝ[X] := MvPolynomial.aeval fun i =>
    C (φ (e (MvPolynomial.X i))) * (1-X) + C (ψ (e (MvPolynomial.X i))) * X
  refine ⟨g.comp e.symm.toAlgHom, ?_, ?_⟩
  · have h : (aeval (0 : ℝ)).comp g = φ.comp e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [g]
    ext x
    exact (DFunLike.congr_fun h (e.symm x)).trans (congrArg φ (e.apply_symm_apply x))
  · have h : (aeval (1 : ℝ)).comp g = ψ.comp e.toAlgHom := by
      apply MvPolynomial.algHom_ext
      intro i
      simp [g]
    ext x
    exact (DFunLike.congr_fun h (e.symm x)).trans (congrArg ψ (e.apply_symm_apply x))

private theorem along (L : R →ₐ[ℝ] ℝ[X]) (u : ℝ) (P : R[X]) :
    Continuous (fun t : ℝ => aevalTower ((aeval t).comp L) u P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ih jh =>
    simp only [map_add]
    exact ih.add jh
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial,map_mul,map_pow,aevalTower_C,aevalTower_X,
      AlgHom.comp_apply]
    exact (L a).continuous_aeval.mul continuous_const

theorem SignChange.rootAway {V : Type} (e : MvPolynomial V ℝ ≃ₐ[ℝ] R)
    {P : R[X]} (h : SignChange P) : RootAway P := by
  obtain ⟨φ,u,v,hu,hv⟩ := h
  intro d hd
  obtain ⟨ψ,hψ⟩ : ∃ ψ : R →ₐ[ℝ] ℝ, ψ d ≠ 0 := by
    by_contra! hn
    apply (map_ne_zero_iff _ e.symm.injective).mpr hd
    apply MvPolynomial.funext
    intro t
    rw [map_zero, ← MvPolynomial.aeval_eq_eval]
    exact hn ((MvPolynomial.aeval t).comp e.symm.toAlgHom)
  obtain ⟨L,h₀,h₁⟩ := line e φ ψ
  let w (t : ℝ) := (aeval t).comp L
  let S := {t : ℝ | aevalTower (w t) u P < 0 ∧ 0 < aevalTower (w t) v P}
  have hconst : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
  have hop : IsOpen S := (isOpen_lt (along L u P) hconst).inter
    (isOpen_lt hconst (along L v P))
  have hz : (0 : ℝ) ∈ S := by
    change aevalTower (w 0) u P < 0 ∧ 0 < aevalTower (w 0) v P
    simpa only [w,h₀] using And.intro hu hv
  obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp hop 0 hz
  have hinf : S.Infinite := (Set.Ioo_infinite (show -ε < ε by linarith)).mono (by
    intro t ht
    apply he
    simpa [Metric.mem_ball,Real.dist_eq,abs_lt] using ht)
  obtain ⟨t,ht,ht'⟩ : ∃ t ∈ S, w t d ≠ 0 := by
    by_contra! hn
    have hl : L d = 0 := (L d).eq_zero_of_infinite_isRoot (hinf.mono (by
      intro t ht
      have h : aeval t (L d) = 0 := hn t ht
      simpa [IsRoot.def,aeval_def] using h))
    exact hψ (by rw [← h₁,AlgHom.comp_apply,hl,map_zero])
  have hc : Continuous fun x : ℝ => aevalTower (w t) x P :=
    P.continuous_eval₂ (w t).toRingHom
  obtain ⟨x,hx⟩ := intermediate_value_univ u v hc (show (0 : ℝ) ∈
    Set.Icc (aevalTower (w t) u P) (aevalTower (w t) v P) from ⟨ht.1.le,ht.2.le⟩)
  exact ⟨w t,x,ht',hx⟩

end
end CRNT.RatioClosure.RealCertificate
