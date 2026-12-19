import CRNT.Deficiency.KineticSubspace

/-!
# Complex corank at fixed positive rates

Full-complex version of Mokhtar, Sridharan & Araujo, Prop. 4.2(iii).
Keeping product-only zero columns counts all terminal classes in the formula.
-/

namespace CRNT.Network

variable {S : Type} [DecidableEq S] [Fintype S] (N : Network S) (κ : N.RateConstants)

/-- Nullity of the complex-indexed linear factor of mass action. -/
noncomputable def complexCorank : ℕ :=
  Module.finrank ℝ (LinearMap.ker (N.complexMap.comp (N.kineticMap κ)))

/-- The excess over the terminal count is precisely the accessible part of the
deficiency subspace, which can depend on the chosen rates. -/
theorem complexCorank_eq :
    N.complexCorank κ = N.numTerminalSLC +
      Module.finrank ℝ (LinearMap.ker N.complexMap ⊓ LinearMap.range (N.kineticMap κ) :
        Submodule ℝ (N.ComplexIdx → ℝ)) := by
  let A := N.kineticMap κ
  have h := LinearMap.finrank_range_add_finrank_ker (N.complexMap.domRestrict A.range)
  rw [LinearMap.range_domRestrict, ← LinearMap.range_comp,
    ← Submodule.finrank_map_subtype_eq A.range
      (LinearMap.ker (N.complexMap.domRestrict A.range)),
    LinearMap.ker_domRestrict, Submodule.map_comap_subtype, inf_comm] at h
  have ha := LinearMap.finrank_range_add_finrank_ker A
  have hc := LinearMap.finrank_range_add_finrank_ker (N.complexMap.comp A)
  have ht : Module.finrank ℝ A.ker = N.numTerminalSLC :=
    N.finrank_ker_kineticMap_eq_numTerminalSLC κ
  unfold complexCorank
  change Module.finrank ℝ (N.complexMap.comp A).ker =
    N.numTerminalSLC + Module.finrank ℝ (LinearMap.ker N.complexMap ⊓ A.range :
      Submodule ℝ (N.ComplexIdx → ℝ))
  omega

theorem complexCorank_bounds :
    max (N.numTerminalSLC : ℤ) (N.numLinkageClasses + N.deficiencyInt) ≤ N.complexCorank κ ∧
    (N.complexCorank κ : ℤ) ≤ N.numTerminalSLC + N.deficiencyInt := by
  have hi : LinearMap.range (N.kineticMap κ) ≤ LinearMap.range N.incidenceMap := by
    rintro _ ⟨v, rfl⟩
    exact N.kineticMap_mem_range_incidenceMap κ v
  have hub := Submodule.finrank_mono (inf_le_inf_left (LinearMap.ker N.complexMap) hi)
  have hδ := N.deficiencyInt_eq_finrank_deficiencySubspace
  unfold deficiencySubspace at hδ
  have hr := LinearMap.finrank_range_add_finrank_ker (N.complexMap.comp (N.kineticMap κ))
  rw [LinearMap.range_comp, ← N.kineticSubspace_eq_map_range, N.finrank_complexIdx_fun] at hr
  have hs : Module.finrank ℝ (N.kineticSubspace κ) ≤ N.stoichRank :=
    Submodule.finrank_mono (N.kineticSubspace_le_stoichSubspace κ)
  change Module.finrank ℝ (N.kineticSubspace κ) + N.complexCorank κ = N.numComplexes at hr
  have hc := N.complexCorank_eq κ
  unfold deficiencyInt at *
  omega

end CRNT.Network
