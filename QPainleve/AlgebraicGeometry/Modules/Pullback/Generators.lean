/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

/-! # Pullback of generating sections -/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Hom

open AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {M : X.Modules} (σ : M.GeneratingSections)

/-- Pull back a generating family of sections along a scheme morphism,
keeping its original index type. -/
noncomputable def generatingSectionsPullback :
    ((pullback g).obj M).GeneratingSections := by
  let G : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf := pullback g
  have : Limits.PreservesColimitsOfSize.{u, u} G :=
    (pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  exact σ.map G (pullbackObjUnitIso g).symm

/-- Pullback preserves the index type of a generating family. -/
@[simp] theorem generatingSectionsPullback_I :
    (g.generatingSectionsPullback σ).I = σ.I := by rfl

/-- Each generator corresponds to the pullback of the original map from the unit. -/
@[simp] theorem generatingSectionsPullback_s (i : (g.generatingSectionsPullback σ).I) :
    (g.generatingSectionsPullback σ).s i =
      SheafOfModules.unitHomEquiv ((pullback g).obj M) ((pullbackObjUnitIso g).inv ≫
        (pullback g).map ((SheafOfModules.unitHomEquiv M).symm
          (σ.s (cast (g.generatingSectionsPullback_I σ) i)))) := by
  let G : SheafOfModules X.ringCatSheaf ⥤ SheafOfModules Y.ringCatSheaf := pullback g
  have : Limits.PreservesColimitsOfSize.{u, u} G :=
    (pullbackPushforwardAdjunction g).leftAdjoint_preservesColimits
  apply (SheafOfModules.unitHomEquiv _).symm_apply_eq.mp
  change (SheafOfModules.unitHomEquiv _).symm
    (SheafOfModules.freeHomEquiv _ (σ.mapFreeHom G (pullbackObjUnitIso g).symm) i) =
      (pullbackObjUnitIso g).inv ≫ G.map ((SheafOfModules.unitHomEquiv M).symm (σ.s i))
  erw [SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
    SheafOfModules.GeneratingSections.mapFreeHom, SheafOfModules.ιFree_mapFreeIso_hom_assoc,
    ← G.map_comp]
  refine congrArg (fun f ↦ (pullbackObjUnitIso g).inv ≫ G.map f) ?_
  exact (SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply σ.π i).symm.trans
    (congrArg (fun s ↦ (SheafOfModules.unitHomEquiv M).symm (s i))
      ((SheafOfModules.freeHomEquiv M).apply_symm_apply σ.s))

instance [σ.IsFiniteType] : (g.generatingSectionsPullback σ).IsFiniteType where
  finite := SheafOfModules.GeneratingSections.IsFiniteType.finite (σ := σ)

end AlgebraicGeometry.Scheme.Hom
