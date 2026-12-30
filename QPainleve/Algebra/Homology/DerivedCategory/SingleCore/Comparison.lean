/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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
  NatIso.ofComponents (fun K ↦
    have : IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
      hα _ ((P.singleCore_iff n K.obj).mp K.property).2
    F.mapIso (isoSingleFunctorHomology K.obj.of n) ≪≫
      asIso (α.app ((homologyFunctor C n).obj K.obj.of))) (by
    intro K L a
    simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Core.inclusion_map, ι_map]
    rw [← F.map_comp_assoc,
      isoSingleFunctorHomology_hom_naturality (q := n) a.hom.iso.hom,
      F.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (α.naturality ((homologyFunctor C n).map a.hom.iso.hom)))

@[simp] theorem singleCoreComparisonIso_hom_app (K : (P.singleCore n).FullSubcategory) :
    (P.singleCoreComparisonIso n α hα).hom.app K =
      F.map (isoSingleFunctorHomology K.obj.of n).hom ≫
        α.app ((homologyFunctor C n).obj K.obj.of) := by rfl

@[simp] theorem singleCoreComparisonIso_inv_app (K : (P.singleCore n).FullSubcategory) :
    (P.singleCoreComparisonIso n α hα).inv.app K =
      have : IsIso (α.app ((homologyFunctor C n).obj K.obj.of)) :=
        hα _ ((P.singleCore_iff n K.obj).mp K.property).2
      inv (α.app ((homologyFunctor C n).obj K.obj.of)) ≫
        F.map (isoSingleFunctorHomology K.obj.of n).inv := by rfl

end CategoryTheory.ObjectProperty
