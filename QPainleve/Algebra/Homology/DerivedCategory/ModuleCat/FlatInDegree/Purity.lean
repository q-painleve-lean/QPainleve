/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Flatness and purity in the ordinary cohomology diagram -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u v w

namespace CategoryTheory.NatTrans

variable {C R : Type*} [Category* C] [Abelian C] [CommRing R]
    [HasDerivedCategory.{v} C] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {F G : C ⥤ ModuleCat.{u} R} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G]

variable {d : ℤ} {X : DerivedCategory C}

local notation "H" => homologyFunctor (ModuleCat R) d
local notation "A" => Functor.obj (homologyFunctor C d) X

/-- Purity of a derived restriction in the supporting degree is purity of
the corresponding arrow in the cohomology object. -/
theorem isPure_app_homology (f : F ⟶ G)
    (h : ((H).map (f.mapDerivedCategory.app X)).hom.IsPure) :
    (f.app (A)).hom.IsPure := by
  let e := (F.mapDerivedCategoryCompHomologyFunctorIso d).app X
  let a := (G.mapDerivedCategoryCompHomologyFunctorIso d).app X
  have he : (f.app (A)) = e.inv ≫ (H).map (f.mapDerivedCategory.app X) ≫ a.hom := by
    rw [← cancel_epi e.hom, Iso.hom_inv_id_assoc]
    exact (f.homologyFunctor_map_mapDerivedCategory_app X d).symm
  rw [he, ModuleCat.hom_comp, ModuleCat.hom_comp]
  exact (a.toLinearEquiv.isPure.comp h).comp e.symm.toLinearEquiv.isPure

/-- A flat cone in degree d gives a pure restriction on ordinary
cohomology when the source has vanishing cohomology in degree d + 1. -/
theorem isPure_app_homology_of_trW (f : F ⟶ G)
    (h : (flatInDegree R d).trW (f.mapDerivedCategory.app X))
    (hF : IsZero ((homologyFunctor _ (d + 1)).obj (F.mapDerivedCategory.obj X))) :
    (f.app (A)).hom.IsPure :=
  f.isPure_app_homology (flatInDegree.isPure_homologyMap h hF)

end CategoryTheory.NatTrans
