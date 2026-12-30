/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Derived.Pullback.Single
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! # Derived pullback of a line bundle along a composite -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated CategoryTheory.MonoidalCategory DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} Y.Modules] {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z}

/-- The derived pullback of a pulled-back line bundle in any degree agrees with
pullback along the composite. -/
theorem nonempty_iso_derivedPullback_singleFunctor_pullback_of_comp
    (e : f ≫ g = k) (M : InvertibleSheaf Z) (d : ℤ) :
    Nonempty (f.derivedPullback.obj
        ((singleFunctor _ d).obj ((InvertibleSheaf.pullback g).obj M).obj) ≅
      (singleFunctor _ d).obj ((InvertibleSheaf.pullback k).obj M).obj) := by
  obtain ⟨i⟩ := f.nonempty_iso_derivedPullback_singleFunctor_invertibleSheaf
    ((InvertibleSheaf.pullback g).obj M) d
  let a := (SheafOfModules.isInvertible X).ι.mapIso
    ((InvertibleSheaf.pullbackCompIsoOfEq e).app M)
  exact ⟨i ≪≫ (singleFunctor _ d).mapIso a⟩

end AlgebraicGeometry.Scheme.Hom
