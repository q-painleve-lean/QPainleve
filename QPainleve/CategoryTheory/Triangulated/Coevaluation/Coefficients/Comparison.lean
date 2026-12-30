/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Diagram
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Graded
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Diagram

/-! # Uniqueness of the derived coefficient diagram over a semisimple ring -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u v w

namespace CategoryTheory.ObjectProperty

variable {R : Type u} [CommRing R] {C : Type*} [Category.{max u v} C] [Preadditive C] [Linear R C]
    [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]
    {E : C} {J : Type*} [Category* J] {T : J ⥤ Triangle C} {X : J ⥤ C}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Bijective (algebraMap R (End E)))
    (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (d : ℤ) [∀ i : ℤ, (shiftFunctor C i).Linear R] [IsSemisimpleRing R]

local notation "V" => coevaluationCoefficients R E d

variable {Y : J ⥤ DerivedCategory (ModuleCat.{max u v} R)}
    (a : ∀ i : ℤ, Y ⋙ homologyFunctor _ i ≅
      T ⋙ Triangle.π₃ ⋙ shiftFunctor C (-(d - i)) ⋙ (linearCoyoneda R C).obj (.op E))

/-- The comparison in all degrees identifies the entire diagram, including its
transition maps. No uniform bound or choice of bases enters the isomorphism. -/
def diagramCoefficientIso : Y ≅ X ⋙ (V) :=
  isoOfHomologyFunctorIso (fun i ↦ a i ≪≫ diagramCoefficientHomologyIso ho hEnd e hT d i)

@[reassoc (attr := simp)]
lemma diagramCoefficientIso_hom_app (j : J) (i : ℤ) :
    (homologyFunctor _ i).map ((diagramCoefficientIso ho hEnd e hT d a).hom.app j) ≫
        (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).hom =
      (a i).hom.app j ≫ (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso.hom := by
  rw [diagramCoefficientIso, homologyFunctor_map_isoOfHomologyFunctorIso_hom_app,
    Iso.trans_hom, NatTrans.comp_app, Category.assoc, diagramCoefficientHomologyIso_hom_app]

@[reassoc (attr := simp)]
lemma diagramCoefficientIso_inv_app (j : J) (i : ℤ) :
    (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).inv ≫
        (homologyFunctor _ i).map ((diagramCoefficientIso ho hEnd e hT d a).inv.app j) =
      (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso.inv ≫ (a i).inv.app j := by
  rw [diagramCoefficientIso, homologyFunctor_map_isoOfHomologyFunctorIso_inv_app,
    Iso.trans_inv, NatTrans.comp_app, diagramCoefficientHomologyIso_inv_app_assoc]

/-- The cohomology comparisons specify the lifted map uniquely. -/
theorem eq_diagramCoefficientIso_hom (f : Y ⟶ X ⋙ (V))
    (hf : ∀ j i, (homologyFunctor _ i).map (f.app j) ≫
        (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).hom =
      (a i).hom.app j ≫ (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso.hom) :
    f = (diagramCoefficientIso ho hEnd e hT d a).hom := by
  ext j
  apply hom_ext_of_homologyFunctor_map
  intro i
  rw [← cancel_mono (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).hom,
    hf, diagramCoefficientIso_hom_app]

end CategoryTheory.ObjectProperty
