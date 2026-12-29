/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.MonoidFamily.Labelled.Pseudofunctor
public import QPainleve.AlgebraicGeometry.Modules.Pullback.Diagram
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Pullback
import TauCeti.CategoryTheory.Endomorphism

/-! # Reindexing full subgroupoids of labelled modules -/

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj] {X Y : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- The fibre presented using modules over the corresponding scheme. -/
abbrev labelledPropertyAt (X : C) :
    ObjectProperty (Mod.Labelled I G (algebraAt A X).X) := P.prop (O X)

local notation "F" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

/-- The given reindexing between these fibres. -/
abbrev windowTransition (f : X ⟶ Y) : F Y ⥤ F X :=
  (P.fullsubcategory.map f.op.toLoc).toFunctor

variable {P}

/-- Scalar automorphisms pull back along the map on global units. -/
@[simp] theorem mapAut_labelledScalars (f : X ⟶ Y) (V : F Y)
    (u : Γ(S.obj Y, ⊤)ˣ) :
    (windowTransition P f).mapAut V (labelledScalars _ V u) =
      labelledScalars _ ((windowTransition P f).obj V)
        (Units.map (S.map f).appTop.hom.toMonoidHom u) := by
  apply Functor.mapAut_injective ((labelledPropertyAt P X).ι ⋙
    Mod.Labelled.forget ⋙ Mod.forget (algebraAt A X).X) _
  apply Aut.ext
  apply Iso.ext
  rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom]
  exact (mapLabelled_scalar (S.map f) (algebraAtMap A f).hom V u).trans
    (labelledScalars_hom _ ((windowTransition P f).obj V)
      (Units.map (S.map f).appTop.hom.toMonoidHom u)).symm

end AlgebraicGeometry.Scheme.Modules.Filtration
