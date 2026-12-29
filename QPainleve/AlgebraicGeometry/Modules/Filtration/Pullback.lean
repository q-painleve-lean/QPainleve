/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap

/-! # Pullback images of labelled steps on schemes -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.Obj
open CategoryTheory.Mod (Labelled)
open CategoryTheory.Functor.LaxMonoidal

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y T : Scheme.{u}} {I : Type*} {A : Y.Modules} [MonObj A] (f : T ⟶ Y)

/-- Pullback carries a family of steps to the family of pullback images. -/
theorem mapLabelled_step {G : Type*} (X : Labelled I G A) :
    ((pullback f).mapLabelled.obj X).step = fun i n ↦ pulled f (X.step i n) :=
  funext fun i ↦ funext fun n ↦ (pulled_eq_imageSubobject f (X.step i n)).symm

/-- Scalar transport through pullback and restriction of the algebra action. -/
theorem mapLabelled_scalar {G : Type*} {B : T.Modules} [MonObj B]
    (a : B ⟶ (pullback f).obj A) [IsMonHom a]
    {P : ObjectProperty (Labelled I G A)} (V : P.FullSubcategory) (u : Γ(Y, ⊤)ˣ) :
    (((pullback f).mapLabelled ⋙ Labelled.restrict a).map
      (labelledScalars P V u).asIso.hom.hom).iso.hom.hom =
        ((pullback f).obj V.obj.W.X).globalSectionsSmul (f.appTop u.val) := by
  change (pullback f).map (labelledScalars P V u).asIso.hom.hom.iso.hom.hom = _
  rw [labelledScalars_hom]
  exact pullback_map_globalSectionsSmul _ _ _

end AlgebraicGeometry.Scheme.Modules.Filtration
