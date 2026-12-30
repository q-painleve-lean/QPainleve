/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Realization
public import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! # The dual coefficient complex of a shifted Hom functor -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory

universe u v w

namespace CategoryTheory

variable (R : Type u) [CommRing R] {C : Type*} [Category.{v} C] [Preadditive C] [Linear R C]
    [HasShift C ℤ] (E : C) (d : ℤ)

/-- The graded dual of maps to shifts of E, with the surface convention when d = 2.
In degree i the input is a map to E[d-i]. -/
def dualShiftGrading : C ⥤ GradedObject ℤ (ModuleCat.{max u v} R) where
  obj X i := ModuleCat.of R (Module.Dual R (X ⟶ E⟦d - i⟧))
  map f i := ModuleCat.ofHom (Linear.leftComp R (E⟦d - i⟧) f).dualMap
  map_id X := by
    apply GradedObject.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext a b
    change a (𝟙 X ≫ b) = a b
    rw [Category.id_comp]
  map_comp f g := by
    apply GradedObject.hom_ext
    intro i
    apply ModuleCat.hom_ext
    ext a b
    change a ((f ≫ g) ≫ b) = a (f ≫ g ≫ b)
    rw [Category.assoc]

@[simp] lemma dualShiftGrading_obj (X : C) (i : ℤ) :
    (dualShiftGrading R E d).obj X i = ModuleCat.of R (Module.Dual R (X ⟶ E⟦d - i⟧)) := by rfl

@[simp] lemma dualShiftGrading_map {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    (dualShiftGrading R E d).map f i =
      eqToHom (dualShiftGrading_obj R E d X i) ≫
        ModuleCat.ofHom (Linear.leftComp R (E⟦d - i⟧) f).dualMap ≫
        eqToHom (dualShiftGrading_obj R E d Y i).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

variable [HasDerivedCategory.{w} (ModuleCat.{max u v} R)]

/-- The coefficient complex is defined directly on objects and morphisms, independently
of any coevaluation triangle. This is the zero-differential realization of the graded dual. -/
def coevaluationCoefficients : C ⥤ DerivedCategory (ModuleCat.{max u v} R) :=
  dualShiftGrading R E d ⋙ ofGradedObject _

lemma coevaluationCoefficients_def :
    coevaluationCoefficients R E d = dualShiftGrading R E d ⋙ ofGradedObject _ := by rfl

/-- Identify the cohomology in each degree with the specified dual module. -/
def coevaluationCoefficientsHomologyIso (X : C) (i : ℤ) :
    (homologyFunctor _ i).obj ((coevaluationCoefficients R E d).obj X) ≅
      ModuleCat.of R (Module.Dual R (X ⟶ E⟦d - i⟧)) :=
  (GradedObject.eval i).mapIso
    ((ofGradedObjectCompGradedHomologyFunctorIso _).app ((dualShiftGrading R E d).obj X))

lemma coevaluationCoefficientsHomologyIso_hom (X : C) (i : ℤ) :
    (coevaluationCoefficientsHomologyIso R E d X i).hom =
      eqToHom (by rw [coevaluationCoefficients_def]; rfl) ≫
        (ofGradedObjectCompGradedHomologyFunctorIso _).hom.app ((dualShiftGrading R E d).obj X) i ≫
        eqToHom (dualShiftGrading_obj R E d X i) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

lemma coevaluationCoefficientsHomologyIso_inv (X : C) (i : ℤ) :
    (coevaluationCoefficientsHomologyIso R E d X i).inv =
      eqToHom (dualShiftGrading_obj R E d X i).symm ≫
        (ofGradedObjectCompGradedHomologyFunctorIso _).inv.app ((dualShiftGrading R E d).obj X) i ≫
        eqToHom (by rw [coevaluationCoefficients_def]; rfl) := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

@[reassoc (attr := simp)]
lemma coevaluationCoefficientsHomologyIso_hom_naturality {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    (homologyFunctor _ i).map ((coevaluationCoefficients R E d).map f) ≫
        (coevaluationCoefficientsHomologyIso R E d Y i).hom =
      (coevaluationCoefficientsHomologyIso R E d X i).hom ≫
        ModuleCat.ofHom (Linear.leftComp R (E⟦d - i⟧) f).dualMap := by
  exact congrFun ((ofGradedObjectCompGradedHomologyFunctorIso _).hom.naturality
    ((dualShiftGrading R E d).map f)) i

@[reassoc (attr := simp)]
lemma coevaluationCoefficientsHomologyIso_inv_naturality {X Y : C} (f : X ⟶ Y) (i : ℤ) :
    ModuleCat.ofHom (Linear.leftComp R (E⟦d - i⟧) f).dualMap ≫
        (coevaluationCoefficientsHomologyIso R E d Y i).inv =
      (coevaluationCoefficientsHomologyIso R E d X i).inv ≫
        (homologyFunctor _ i).map ((coevaluationCoefficients R E d).map f) := by
  exact congrFun ((ofGradedObjectCompGradedHomologyFunctorIso _).inv.naturality
    ((dualShiftGrading R E d).map f)) i

end CategoryTheory
