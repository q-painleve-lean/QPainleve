/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.ScalarOrbit.Automorphisms
public import QPainleve.AlgebraicGeometry.Modules.Diagram.Invertible
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import TauCeti.CategoryTheory.Bicategory.Functor.Core

/-! # Base change for the character of a family of lines -/

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.Pseudofunctor.StrongTrans

universe u

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (L : F ⟶ (linesOn S).fullsubcategory.core)
    {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- The character of a line commutes with arbitrary base change. -/
theorem lineCharacter_mapAut (f : X ⟶ Y) (V : F.obj (O Y)) (b : Aut V) :
    (L.app (O X)).toFunctor.lineCharacter ((F.map f.op.toLoc).toFunctor.obj V)
      ((F.map f.op.toLoc).toFunctor.mapAut V b) =
    Units.map (S.map f).appTop.hom.toMonoidHom ((L.app (O Y)).toFunctor.lineCharacter V b) := by
  let e := L.naturalityObjIso f.op.toLoc V
  let k := e.hom.iso.hom.hom
  let _ : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _
      ((L.app (O X)).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj V)).of.obj :=
    ((L.app (O X)).toFunctor.obj ((F.map f.op.toLoc).toFunctor.obj V)).of.property
  apply Units.ext
  apply globalSectionsSmul_injective ((L.app (O X)).toFunctor.obj
    ((F.map f.op.toLoc).toFunctor.obj V)).of.obj
  have : IsIso k := (Functor.mapIso
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible _).ι e.hom.iso).isIso_hom
  apply (cancel_mono k).mp
  change _ ≫ k = globalSectionsSmul _
    ((S.map f).appTop ↑((L.app (O Y)).toFunctor.lineCharacter V b)) ≫ k
  erw [Functor.globalSectionsSmul_lineCharacter, globalSectionsSmul_naturality,
    ← pullback_map_globalSectionsSmul, Functor.globalSectionsSmul_lineCharacter]
  exact congrArg (fun z ↦ z.iso.hom.hom) (L.naturalityObjIso_hom_naturality f.op.toLoc b.asIso.hom)

end CategoryTheory.Pseudofunctor.StrongTrans
