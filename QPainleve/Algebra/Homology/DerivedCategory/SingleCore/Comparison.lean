/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Single.Comparison
public import QPainleve.Algebra.Homology.DerivedCategory.SingleCore.Basic

/-! # Comparisons on complexes concentrated in one degree -/

public noncomputable section

open CategoryTheory DerivedCategory

universe u v w

namespace CategoryTheory.ObjectProperty

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
    {D : Type*} [Category* D] (P : ObjectProperty (Core C)) [P.IsClosedUnderIsomorphisms]
    (n : ℤ) {F : DerivedCategory C ⥤ D} {G : C ⥤ D} (α : singleFunctor C n ⋙ F ⟶ G)
    (hα : ∀ M : Core C, P M → IsIso (α.app M.of))

/-- If a comparison on single objects is invertible on a class of coefficients,
it identifies the two functors on the entire single-degree groupoid. -/
def singleCoreComparisonIso :
    (P.singleCore n).ι ⋙ Core.inclusion _ ⋙ F ≅
      (P.singleCore n).ι ⋙ Core.inclusion _ ⋙ homologyFunctor C n ⋙ G :=
  have (K : (P.singleCore n).FullSubcategory) :
      IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
    hα _ ((P.singleCore_iff n K.obj).mp K.property).2
  NatIso.ofComponents (fun K ↦ singleFunctorComparisonIso α K.obj.of)
    fun {_ _} a ↦ singleFunctorComparisonIso_hom_naturality α a.hom.iso.hom

@[simp] theorem singleCoreComparisonIso_hom_app (K : (P.singleCore n).FullSubcategory) :
    (P.singleCoreComparisonIso n α hα).hom.app K =
      F.map (isoSingleFunctorHomology K.obj.of n).hom ≫
        α.app ((homologyFunctor C n).obj K.obj.of) := by
  have : IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
    hα _ ((P.singleCore_iff n K.obj).mp K.property).2
  exact singleFunctorComparisonIso_hom α K.obj.of

@[simp] theorem singleCoreComparisonIso_inv_app (K : (P.singleCore n).FullSubcategory) :
    (P.singleCoreComparisonIso n α hα).inv.app K =
      have : IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
        hα _ ((P.singleCore_iff n K.obj).mp K.property).2
      inv (α.app ((homologyFunctor C n).obj K.obj.of)) ≫
        F.map (isoSingleFunctorHomology K.obj.of n).inv := by
  have : IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
    hα _ ((P.singleCore_iff n K.obj).mp K.property).2
  exact singleFunctorComparisonIso_inv α K.obj.of

end CategoryTheory.ObjectProperty
