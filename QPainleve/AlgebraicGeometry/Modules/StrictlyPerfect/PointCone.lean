/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Support
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Cone

/-! # Recovering a complex from a cone supported in codimension two -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory MonoidalCategory CochainComplex Order

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

universe w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {A P : CochainComplex X.Modules ℤ}

/-- If a map from a shifted coefficient complex to a line twist has cone
supported in codimension at least two, the coefficient complex determines
both the rank and the determinant of the untwisted target. -/
theorem virtualRank_and_determinantClass_of_two_le_coheight_mappingCone
    (hA : isStrictlyPerfect X A) (hP : isStrictlyPerfect X P)
    (L : InvertibleSheaf X) (g : P⟦(1 : ℤ)⟧ ⟶
      ((tensorRight L.obj).mapHomologicalComplex (.up ℤ)).obj A)
    (hs : ∀ x ∈ cohomologySupport (Q.obj (mappingCone g)), 2 ≤ coheight x) (y : X) :
    hA.virtualRank y = -hP.virtualRank y ∧
      hA.determinantClass = hP.determinantClass⁻¹ * LineBundleClass.mk L ^ hP.virtualRank y := by
  let hc := (isStrictlyPerfect X).prop_mappingCone g
    ((isStrictlyPerfect X).le_shift (1 : ℤ) _ hP)
    (hA.map_tensorRight ((InvertibleSheaf.toFiniteLocallyFree X).obj L))
  obtain ⟨hr, hd⟩ := hc.virtualRank_eq_zero_and_determinantClass_eq_one_of_two_le_coheight hs
  have he := hA.virtualRank_and_determinantClass_of_mappingCone hP L g y
    (fun z ↦ hA.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace z y) (congrFun hr y)
  rw [hd, one_mul] at he
  exact he

/-- A point cone with a coefficient complex of virtual rank one and trivial
determinant yields rank minus one and precisely the twisting line class. -/
theorem virtualRank_and_determinantClass_of_mappingCone_iso_skyscraperResidueField
    (hA : isStrictlyPerfect X A) (hP : isStrictlyPerfect X P)
    (L : InvertibleSheaf X) (g : P⟦(1 : ℤ)⟧ ⟶
      ((tensorRight L.obj).mapHomologicalComplex (.up ℤ)).obj A)
    {x : X} (hx : 2 ≤ coheight x) {i : ℤ}
    (e : Q.obj (mappingCone g) ≅
      (DerivedCategory.singleFunctor X.Modules i).obj (skyscraperResidueField x))
    (hr : hP.virtualRank x = 1) (hd : hP.determinantClass = 1) :
    (∀ y : X, hA.virtualRank y = -1) ∧ hA.determinantClass = LineBundleClass.mk L := by
  have he := hA.virtualRank_and_determinantClass_of_two_le_coheight_mappingCone hP L g
    (fun _ hy ↦ hx.trans
      (coheight_le_coheight_of_iso_skyscraperResidueField_of_mem_cohomologySupport e hy)) x
  rw [hr, hd, inv_one, one_mul, zpow_one] at he
  exact ⟨fun y ↦ (hA.isLocallyConstant_virtualRank.apply_eq_of_preconnectedSpace y x).trans he.1,
    he.2⟩

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
