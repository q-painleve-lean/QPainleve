/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Flat
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

/-! # Flat base change of cohomology supports -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules DerivedCategory

universe u w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S T : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    [HasDerivedCategory.{w'} Y.Modules] (p : Y ⟶ X) [Flat p] (K : DerivedCategory X.Modules)

/-- No boundedness or coherence assumptions are needed for a flat change of space. -/
@[simp] theorem stalkSupport_homologyFunctor_mapDerivedCategory_pullback (j : ℤ) :
    ((homologyFunctor Y.Modules j).obj ((pullback p).mapDerivedCategory.obj K)).stalkSupport =
      p ⁻¹' ((homologyFunctor X.Modules j).obj K).stalkSupport := by
  refine (stalkSupport_eq_of_iso
    (((pullback p).mapDerivedCategoryCompHomologyFunctorIso j).app K)).trans ?_
  exact stalkSupport_pullback_of_flat _ p

/-- Under flat pullback the union of all cohomological supports pulls back. -/
@[simp] theorem cohomologySupport_pullback :
    cohomologySupport ((pullback p).mapDerivedCategory.obj K) = p ⁻¹' cohomologySupport K := by
  simp only [cohomologySupport_def, stalkSupport_homologyFunctor_mapDerivedCategory_pullback,
    Set.preimage_iUnion]

/-- Images of the supports for any set of degrees commute with a cartesian
change of base when the projection of total spaces is flat. -/
theorem image_stalkSupport_homologyFunctor_of_isPullback {f : X ⟶ S} {g : T ⟶ S}
    {q : Y ⟶ T} (H : IsPullback p q f g) (D : Set ℤ) :
    (⋃ j ∈ D, q '' ((homologyFunctor Y.Modules j).obj
      ((pullback p).mapDerivedCategory.obj K)).stalkSupport) =
        g ⁻¹' (⋃ j ∈ D, f '' ((homologyFunctor X.Modules j).obj K).stalkSupport) := by
  simp only [Set.preimage_iUnion, stalkSupport_homologyFunctor_mapDerivedCategory_pullback,
    Scheme.image_preimage_eq_of_isPullback H]

end AlgebraicGeometry.Scheme.Hom
