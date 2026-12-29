/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

/-! # Evaluation of a linear functional after pullback -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]

/-- Evaluation commutes with pulling back a section and identifying
the pulled back bundle with a prescribed one. -/
@[reassoc]
theorem pullbackInternalDualComparison_comp_pre_comp_evaluation
    {N : Y.Modules} (i : (pullback p).obj M ≅ N)
    (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (h : i.hom.app ⊤ (p.pullbackSections M ⊤ s) = t) :
    letI hN := (isFiniteLocallyFree Y).prop_of_iso i
      ((isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType _).mpr
        ⟨inferInstance, inferInstance⟩)
    letI := hN.1
    letI := hN.2
    p.pullbackInternalDualComparison M ≫
        (MonoidalClosed.pre i.inv).app (𝟙_ Y.Modules) ≫
        N.dualHomUnitEquiv.symm (N.unitHomEquivTop.symm t) =
      (pullback p).map (M.dualHomUnitEquiv.symm (M.unitHomEquivTop.symm s)) ≫
        (pullbackObjUnitIso p).hom := by
  have hN := (isFiniteLocallyFree Y).prop_of_iso i
    ((isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType _).mpr ⟨inferInstance, inferInstance⟩)
  have := hN.1
  have := hN.2
  erw [← h, app_pullbackSections_eq_unitHomEquivTop_comp, Equiv.symm_apply_apply,
    ← dualHomUnitEquiv_symm_comp, Category.assoc, Category.assoc, i.hom_inv_id,
    Category.comp_id, dualHomUnitEquiv_symm_apply M (M.unitHomEquivTop.symm s)]
  simpa only [dualHomUnitEquiv_symm_apply, Scheme.Hom.pullbackInternalDualComparison_def,
    Category.assoc] using
    (p.pullback_map_evaluation_comp_pullbackObjUnitIso_hom M (M.unitHomEquivTop.symm s)).symm

end AlgebraicGeometry.Scheme.Hom
