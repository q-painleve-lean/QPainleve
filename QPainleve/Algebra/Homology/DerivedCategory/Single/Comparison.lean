/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-! # Extending a comparison on single objects to complexes in one degree -/

public noncomputable section

open CategoryTheory

universe u v w

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type*} [Category* D] {n : ℤ} {F : DerivedCategory C ⥤ D} {G : C ⥤ D}
    (α : singleFunctor C n ⋙ F ⟶ G)
    (K : DerivedCategory C) [K.IsGE n] [K.IsLE n]
    [IsIso (α.app ((homologyFunctor C n).obj K))]

/-- A comparison on single objects that is invertible at the only homology
of a complex computes the value of the functor on that complex. -/
def singleFunctorComparisonIso :
    F.obj K ≅ G.obj ((homologyFunctor C n).obj K) :=
  F.mapIso (isoSingleFunctorHomology K n) ≪≫ asIso (α.app ((homologyFunctor C n).obj K))

@[simp] theorem singleFunctorComparisonIso_hom :
    (singleFunctorComparisonIso α K).hom =
      F.map (isoSingleFunctorHomology K n).hom ≫ α.app ((homologyFunctor C n).obj K) := by rfl

@[simp] theorem singleFunctorComparisonIso_inv :
    (singleFunctorComparisonIso α K).inv =
      inv (α.app ((homologyFunctor C n).obj K)) ≫ F.map (isoSingleFunctorHomology K n).inv := by rfl

variable {K} {L : DerivedCategory C} [L.IsGE n] [L.IsLE n]
    [IsIso (α.app ((homologyFunctor C n).obj L))]

/-- Naturality holds for all maps of such complexes, including noninvertible ones. -/
@[reassoc]
theorem singleFunctorComparisonIso_hom_naturality (a : K ⟶ L) :
    F.map a ≫ (singleFunctorComparisonIso α L).hom =
      (singleFunctorComparisonIso α K).hom ≫ G.map ((homologyFunctor C n).map a) := by
  rw [singleFunctorComparisonIso_hom, singleFunctorComparisonIso_hom, ← F.map_comp_assoc,
    isoSingleFunctorHomology_hom_naturality (q := n) a, F.map_comp, Category.assoc, Category.assoc]
  exact congrArg (_ ≫ ·) (α.naturality ((homologyFunctor C n).map a))

end DerivedCategory
