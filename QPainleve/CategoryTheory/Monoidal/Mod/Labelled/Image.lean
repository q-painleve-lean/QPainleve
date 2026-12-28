/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Image
public import QPainleve.CategoryTheory.Subobject.MapIso
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic
public import TauCeti.CategoryTheory.Monoidal.Mod.Map

/-!
# Images of labelled modules under lax monoidal functors

A family of subobjects transports by taking the images of their inclusions,
which need not stay monic.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

open scoped CategoryTheory.Obj

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Balanced D] [HasImages D] [HasEqualizers D]
    (F : C ⥤ D)

/-- Transport along an isomorphism commutes with forming the image of
the mapped subobject. -/
theorem imageSubobject_map_mapIsoToOrderIso {M N : C} (e : M ≅ N) (U : Subobject M) :
    imageSubobject (F.map (Subobject.mapIsoToOrderIso e U).arrow) =
      Subobject.mapIsoToOrderIso (F.mapIso e) (imageSubobject (F.map U.arrow)) := by
  rw [Subobject.mapIsoToOrderIso_apply, Subobject.mapIsoToOrderIso_apply,
    ← Subobject.exists_iso_map (F.mapIso e).hom, Subobject.exists_obj_imageSubobject]
  conv_lhs => rw [← Subobject.mk_arrow U, Subobject.map_mk]
  rw [imageSubobject_map_mk_arrow, map_comp]
  rfl

/-- Image of a subobject after applying a functor. -/
abbrev imageStep {M : C} (U : Subobject M) : Subobject (F.obj M) :=
  imageSubobject (F.map U.arrow)

variable [MonoidalCategory C] [MonoidalCategory D] [F.LaxMonoidal]
    {A : C} [MonObj A] {I G : Type*}

/-- Transport a module by the lax monoidal functor and its steps by images. -/
@[expose, simps! obj_W obj_step map_iso]
def mapLabelled : Mod.Labelled I G A ⥤ Mod.Labelled I G (F.obj A) where
  obj M := ⟨(F.mapMod A).obj M.W, fun i n ↦ F.imageStep (M.step i n)⟩
  map g := ⟨(F.mapMod A).mapIso g.iso,
    fun i n ↦ (F.imageSubobject_map_mapIsoToOrderIso ((Mod.forget A).mapIso g.iso) _).symm.trans
      (congrArg F.imageStep (g.map_step i n))⟩
  map_id X := Mod.Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _ (F.map_id X.W.X)))
  map_comp g h := Mod.Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _
    (F.map_comp g.iso.hom.hom h.iso.hom.hom)))

end CategoryTheory.Functor
