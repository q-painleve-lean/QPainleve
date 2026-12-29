/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

/-! # Evaluation of a linear functional after pullback -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (p : Y ⟶ X) (M : X.Modules) [M.IsLocallyFree] [M.IsFiniteType]

open Functor.OplaxMonoidal

/-- Under the comparison with the dual of the pulled back bundle, a
section gives the pullback of its original functional. -/
@[reassoc]
theorem pullbackInternalDualComparison_comp_dualHomUnitEquiv_symm (s : 𝟙_ X.Modules ⟶ M) :
    p.pullbackInternalDualComparison M ≫ ((pullback p).obj M).dualHomUnitEquiv.symm
        ((pullbackObjUnitIso p).inv ≫ (pullback p).map s) =
      (pullback p).map (M.dualHomUnitEquiv.symm s) ≫ (pullbackObjUnitIso p).hom := by
  let D := (ihom M).obj (𝟙_ X.Modules)
  have hu : (λ_ ((pullback p).obj D)).inv ≫ (pullbackObjUnitIso p).inv ▷ _ =
      (pullback p).map (λ_ D).inv ≫ δ (pullback p) _ _ := by
    rw [Functor.OplaxMonoidal.left_unitality (pullback p) D, pullback_η]
    simp only [Category.assoc, ← MonoidalCategory.comp_whiskerRight, Iso.hom_inv_id,
      MonoidalCategory.id_whiskerRight, Category.comp_id]
  rw [dualHomUnitEquiv_symm_apply, dualHomUnitEquiv_symm_apply,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, comp_whiskerRight,
    Category.assoc, reassoc_of% hu]
  simp only [D, Functor.map_comp, Category.assoc, δ_natural_left_assoc,
    ← id_tensorHom, pullbackInternalDualComparison_evaluation]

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
