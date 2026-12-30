/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Map.Basic

/-!
# Images of labelled modules under lax monoidal functors

A family of subobjects transports by taking the images of their inclusions,
which need not stay monic.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [HasImages D]
    (F : C ⥤ D)

variable [MonoidalCategory C] [MonoidalCategory D] [F.LaxMonoidal]
    {A : C} [MonObj A] {I G : Type*}

/-- Transport a module by the lax monoidal functor and its steps by images. -/
@[expose, simps! obj_W obj_step map_iso]
def mapLabelled : Mod.Labelled I G A ⥤ Mod.Labelled I G (F.obj A) where
  obj M :=
    let step : I → G → Subobject (F.obj M.W.X) := fun i n ↦
      imageSubobject (F.map (M.step i n).arrow)
    ⟨(F.mapMod A).obj M.W, step⟩
  map g := ⟨(F.mapMod A).mapIso g.iso,
    fun i n ↦ (F.imageSubobject_map_mapIsoToOrderIso ((Mod.forget A).mapIso g.iso) _).symm.trans
      (congrArg (fun U : Subobject _ ↦ imageSubobject (F.map U.arrow)) (g.map_step i n))⟩
  map_id X := Mod.Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _ (F.map_id X.W.X)))
  map_comp g h := Mod.Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _
    (F.map_comp g.iso.hom.hom h.iso.hom.hom)))

end CategoryTheory.Functor
