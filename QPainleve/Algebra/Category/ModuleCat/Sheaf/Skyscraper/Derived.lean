/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Exact
public import QPainleve.Algebra.Category.ModuleCat.Sheaf.Skyscraper.Support
public import TauCeti.Algebra.Homology.DerivedCategory.Adjunction

/-! # The derived category of complexes supported at a closed point -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace TauCeti.SheafOfModules DerivedCategory

universe u w w'

namespace SheafOfModules

variable {X : TopCat.{u}} (R : Sheaf (Opens.grothendieckTopology X) CommRingCat.{u})
  {x : X}

variable [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
  [HasDerivedCategory.{w'} (ModuleCat.{u}
    (TopCat.Presheaf.stalk (C := CommRingCat) R.obj x))]

instance : (skyscraperFunctor R x).mapDerivedCategory.Full :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulMapDerivedCategory.full

instance : (skyscraperFunctor R x).mapDerivedCategory.Faithful :=
  (stalkSkyscraperAdjunction R x).fullyFaithfulMapDerivedCategory.faithful

/-- An unbounded derived object comes from a complex of stalk modules at a closed
point if and only if all its cohomology sheaves vanish off that point. -/
theorem essImage_mapDerivedCategory_skyscraperFunctor_iff (hx : IsClosed ({x} : Set X))
    (K : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :
    (skyscraperFunctor R x).mapDerivedCategory.essImage K ↔
      ∀ i : ℤ, ∀ y : X, y ≠ x → IsZero ((stalkFunctor R y).obj ((homologyFunctor _ i).obj K)) := by
  rw [← (stalkSkyscraperAdjunction R x).mapDerivedCategory.isIso_unit_app_iff_mem_essImage,
    (stalkSkyscraperAdjunction R x).isIso_mapDerivedCategory_unit_app_iff]
  exact forall_congr' fun i ↦ isIso_stalkSkyscraperAdjunction_unit_app_iff R hx _

end SheafOfModules
