/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.BaseChange

/-! # The sheaf of a closed subscheme commutes with arbitrary pullback -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X Y : Scheme.{u}} (I : Y.IdealSheafData) (f : X ⟶ Y)

local notation "F" => Scheme.Modules.pullback f

private theorem subschemeComap_isPullback :
    IsPullback (I.comap f).subschemeι (subschemeMap (I.comap f) I f (I.le_map_comap f))
      f I.subschemeι :=
  isPullback_of_isClosedImmersion _ _ _ _ (by simp) (by simp)

/-- Pullback identifies the structure sheaf of a closed subscheme viewed
on the ambient scheme with the quotient by the inverse image ideal. -/
def pullbackPushforwardSubschemeIso :
    (F).obj I.pushforwardSubscheme ≅ (I.comap f).pushforwardSubscheme :=
  (I.subschemeComap_isPullback f).flip.pullbackPushforwardUnitIso

@[reassoc (attr := simp)]
theorem map_toPushforwardSubscheme_pullbackPushforwardSubschemeIso_hom :
    (F).map I.toPushforwardSubscheme ≫ (I.pullbackPushforwardSubschemeIso f).hom =
      (pullbackObjUnitIso f).hom ≫ (I.comap f).toPushforwardSubscheme := by
  rw [toPushforwardSubscheme_def, toPushforwardSubscheme_def]
  have hp := (I.subschemeComap_isPullback f).flip
  exact hp.pullback_map_unitToPushforwardObjUnit_comp_pullbackPushforwardUnitIso_hom

@[reassoc (attr := simp)]
theorem toPushforwardSubscheme_pullbackPushforwardSubschemeIso_inv :
    (I.comap f).toPushforwardSubscheme ≫ (I.pullbackPushforwardSubschemeIso f).inv =
      (pullbackObjUnitIso f).inv ≫ (F).map I.toPushforwardSubscheme := by
  rw [← cancel_mono (I.pullbackPushforwardSubschemeIso f).hom]
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
    map_toPushforwardSubscheme_pullbackPushforwardSubschemeIso_hom, Iso.inv_hom_id_assoc]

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
