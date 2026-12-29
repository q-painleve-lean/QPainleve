/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Evaluation of a linear functional after pullback -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]

/-- Under the comparison with the dual of the pulled back bundle, a
section gives the pullback of its original functional. -/
@[reassoc]
theorem pullbackInternalDualComparison_comp_dualHomUnitEquiv_symm (s : 𝟙_ X.Modules ⟶ M) :
    p.pullbackInternalDualComparison M ≫ ((pullback p).obj M).dualHomUnitEquiv.symm
        ((pullbackObjUnitIso p).inv ≫ (pullback p).map s) =
      (pullback p).map (M.dualHomUnitEquiv.symm s) ≫ (pullbackObjUnitIso p).hom := by
  simpa only [dualHomUnitEquiv_symm_apply, Scheme.Hom.pullbackInternalDualComparison_def,
    Category.assoc] using (p.pullback_map_evaluation_comp_pullbackObjUnitIso_hom M s).symm

/-- Evaluation commutes with pulling back a section and identifying
the pulled back bundle with a prescribed one. -/
@[reassoc]
theorem pullbackInternalDualComparison_comp_pre_comp_evaluation
    {N : Y.Modules} [N.IsLocallyFree] [N.IsFiniteType] (i : (pullback p).obj M ≅ N)
    (s : Γ(M, ⊤)) (t : Γ(N, ⊤)) (h : i.hom.app ⊤ (p.pullbackSections M ⊤ s) = t) :
    p.pullbackInternalDualComparison M ≫
        (MonoidalClosed.pre i.inv).app (𝟙_ Y.Modules) ≫
        N.dualHomUnitEquiv.symm (N.unitHomEquivTop.symm t) =
      (pullback p).map (M.dualHomUnitEquiv.symm (M.unitHomEquivTop.symm s)) ≫
        (pullbackObjUnitIso p).hom := by
  erw [← h, app_pullbackSections_eq_unitHomEquivTop_comp, Equiv.symm_apply_apply,
    ← dualHomUnitEquiv_symm_comp, Category.assoc, Category.assoc, i.hom_inv_id,
    Category.comp_id, p.pullbackInternalDualComparison_comp_dualHomUnitEquiv_symm]

end AlgebraicGeometry.Scheme.Hom
