/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import TauCeti.CategoryTheory.Triangulated.Triangle.Iso

/-! # Exact comparisons applied to a single object -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory

universe w w'

namespace CategoryTheory.NatTrans

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w'} D]
    {F G : C ⥤ D} [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (X : C) (d : ℤ)

local notation "A" => Functor.obj (singleFunctor C d) X

/-- Transport the derived comparison triangle on a single object to the
triangle of the original comparison placed in the same degree. -/
theorem distinguished_singleFunctor_map_app_of_mapDerivedCategory_app
    {U : DerivedCategory D} {f : U ⟶ F.mapDerivedCategory.obj (A)}
    {δ : G.mapDerivedCategory.obj (A) ⟶ U⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f (τ.mapDerivedCategory.app (A)) δ ∈ distTriang _) :
    Triangle.mk (f ≫ (F.mapDerivedCategorySingleFunctor d).hom.app X)
      ((singleFunctor _ d).map (τ.app X))
      ((G.mapDerivedCategorySingleFunctor d).inv.app X ≫ δ) ∈ distTriang _ := by
  simpa [mapDerivedCategory_app_singleFunctor_obj] using
    distinguished_mk_of_iso hT (Iso.refl _) ((F.mapDerivedCategorySingleFunctor d).app X)
      ((G.mapDerivedCategorySingleFunctor d).app X)

end CategoryTheory.NatTrans
