/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.CategoryTheory.Monoidal.Mod.Map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Basic

/-!
# Base change for labelled modules
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open CategoryTheory.Mod (Labelled)

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} {I : Type*} {A : Y.Modules} [MonObj A] {B : T.Modules} [MonObj B]
    (f : T ⟶ Y) (a : B ⟶ (pullback f).obj A) [IsMonHom a]

/-- Pull back a module with its labelled steps, then restrict scalars. -/
@[expose, simps! obj_W obj_step map_iso]
def pullLabelled {G : Type*} : Labelled I G A ⥤ Labelled I G B where
  obj X := ⟨(Mod.comap a).obj (((pullback f).mapMod A).obj X.W),
    fun i n ↦ pulled f (X.step i n)⟩
  map g := ⟨(Mod.comap a).mapIso (((pullback f).mapMod A).mapIso g.iso),
    fun i n ↦ (pulled_mapIso f ((Mod.forget A).mapIso g.iso) _).symm.trans
      (congrArg (pulled f) (g.map_step i n))⟩
  map_id X := Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _ ((pullback f).map_id X.W.X)))
  map_comp g h := Labelled.Arrow.ext (Iso.ext (Mod.hom_ext _ _
    ((pullback f).map_comp g.iso.hom.hom h.iso.hom.hom)))

end AlgebraicGeometry.Scheme.Modules.Filtration
