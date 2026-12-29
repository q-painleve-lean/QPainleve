/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.RightExact

/-! # The sheaf of a closed subscheme commutes with arbitrary pullback -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)

local notation "F" => Scheme.Modules.pullback f

private instance epi_map_toPushforwardSubscheme :
    Epi ((ShortComplex.mk _ _ I.sheafι_toPushforwardSubscheme).map (F)).g :=
  inferInstanceAs (Epi ((F).map I.toPushforwardSubscheme))

private def pullbackSheafιArrowIso :
    Arrow.mk ((F).map I.sheafι) ≅ Arrow.mk (I.pullbackSheafHom f ≫ (I.comap f).sheafι) :=
  Arrow.isoMk (Iso.refl _) (pullbackObjUnitIso f) (by
    rw [Iso.refl_hom, Category.id_comp]
    exact I.pullbackSheafHom_sheafι f)

/-- Pullback identifies the structure sheaf of a closed subscheme viewed
on the ambient scheme with the quotient by the inverse image ideal. -/
def pullbackPushforwardSubschemeIso :
    (F).obj I.pushforwardSubscheme ≅ (I.comap f).pushforwardSubscheme :=
  CokernelCofork.mapIsoOfIsColimit
    (exact_map_pullback f I.shortExact_toPushforwardSubscheme.exact).gIsCokernel
    (isCokernelEpiComp (I.comap f).shortExact_toPushforwardSubscheme.exact.gIsCokernel
      (I.pullbackSheafHom f) rfl)
    (pullbackSheafιArrowIso I f)

@[reassoc (attr := simp)]
theorem map_toPushforwardSubscheme_pullbackPushforwardSubschemeIso_hom :
    (F).map I.toPushforwardSubscheme ≫ (I.pullbackPushforwardSubschemeIso f).hom =
      (pullbackObjUnitIso f).hom ≫ (I.comap f).toPushforwardSubscheme := by
  exact CokernelCofork.π_mapOfIsColimit _
    (exact_map_pullback f I.shortExact_toPushforwardSubscheme.exact).gIsCokernel
    (pullbackSheafιArrowIso I f).hom

@[reassoc (attr := simp)]
theorem toPushforwardSubscheme_pullbackPushforwardSubschemeIso_inv :
    (I.comap f).toPushforwardSubscheme ≫ (I.pullbackPushforwardSubschemeIso f).inv =
      (pullbackObjUnitIso f).inv ≫ (F).map I.toPushforwardSubscheme := by
  exact CokernelCofork.π_mapOfIsColimit _
    (isCokernelEpiComp (I.comap f).shortExact_toPushforwardSubscheme.exact.gIsCokernel
      (I.pullbackSheafHom f) rfl)
    (pullbackSheafιArrowIso I f).inv

variable {I} in
/-- The pullback identification is compatible with restriction to smaller subschemes. -/
@[reassoc]
theorem pullbackPushforwardSubschemeIso_hom_naturality
    {J : Y.IdealSheafData} (h : I ≤ J) :
    (F).map (pushforwardSubschemeMap h) ≫ (J.pullbackPushforwardSubschemeIso f).hom =
      (I.pullbackPushforwardSubschemeIso f).hom ≫ pushforwardSubschemeMap (comap_mono f h) := by
  rw [← cancel_epi ((F).map I.toPushforwardSubscheme), ← Category.assoc, ← Functor.map_comp]
  simp

end AlgebraicGeometry.Scheme.IdealSheafData
