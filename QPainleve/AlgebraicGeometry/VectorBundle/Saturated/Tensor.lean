/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Exact
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-! # Tensoring a saturated subbundle by a vector bundle -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E : FiniteLocallyFreeSheaf X}
    (L : Submodule X.functionField ((genericFiber X).obj E).obj) (F : FiniteLocallyFreeSheaf X)

private theorem shortExact_whiskerLeft_saturatedSubbundle :
    ((ShortComplex.mk _ _ (E.saturatedSubbundleι_comp_quotientSaturatedSubbundleπ L hX)).map
      (tensorLeft F.obj)).ShortExact :=
  Scheme.Modules.shortExact_map_tensorLeft_of_isFiniteLocallyFree_X₃ F.obj
    (E.shortExact_quotientSaturatedSubbundle L hX) (E.quotientSaturatedSubbundle L hX).property

local instance : Mono (F ◁ E.saturatedSubbundleι L hX).hom :=
  (shortExact_whiskerLeft_saturatedSubbundle hX L F).mono_f

/-- The tensor of a saturated inclusion still has saturated image. -/
theorem affineRange_whiskerLeft_saturatedSubbundleι :
    (F ◁ E.saturatedSubbundleι L hX).hom.affineRange = (F ⊗ E).saturatedSubsheaf
      (LinearMap.range ((genericFiber X).map (F ◁ E.saturatedSubbundleι L hX)).hom.hom) := by
  exact affineRange_eq_saturatedSubsheaf_of_exact
    (f := F ◁ E.saturatedSubbundleι L hX) (g := F ◁ E.quotientSaturatedSubbundleπ L hX)
    (w := (ShortComplex.mk _ _ (E.saturatedSubbundleι_comp_quotientSaturatedSubbundleπ L hX)
      |>.map (tensorLeft F.obj)).zero)
    (shortExact_whiskerLeft_saturatedSubbundle hX L F).exact

/-- Saturation of the induced image on the tensor product gives the
tensor product with the original saturation. -/
def whiskerLeftSaturatedIso :
    (F ⊗ E.saturatedSubbundle L hX).obj ≅
      ((F ⊗ E).saturatedSubbundle
        (LinearMap.range ((genericFiber X).map (F ◁ E.saturatedSubbundleι L hX)).hom.hom) hX).obj :=
  isoSaturatedSubbundle hX _ (affineRange_whiskerLeft_saturatedSubbundleι hX L F)

@[reassoc (attr := simp↓)]
theorem whiskerLeftSaturatedIso_hom_comp_ι :
    (whiskerLeftSaturatedIso hX L F).hom ≫
      ((F ⊗ E).saturatedSubbundleι
        (LinearMap.range ((genericFiber X).map (F ◁ E.saturatedSubbundleι L hX)).hom.hom) hX).hom =
      (F ◁ E.saturatedSubbundleι L hX).hom := by
  rw [whiskerLeftSaturatedIso]
  exact isoSaturatedSubbundle_hom_comp_ι _ _ _

@[reassoc (attr := simp↓)]
theorem whiskerLeftSaturatedIso_inv_comp_whiskerLeft :
    (whiskerLeftSaturatedIso hX L F).inv ≫ (F ◁ E.saturatedSubbundleι L hX).hom =
      ((F ⊗ E).saturatedSubbundleι
        (LinearMap.range ((genericFiber X).map (F ◁ E.saturatedSubbundleι L hX)).hom.hom)
        hX).hom := by
  rw [Iso.inv_comp_eq, whiskerLeftSaturatedIso_hom_comp_ι]

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
