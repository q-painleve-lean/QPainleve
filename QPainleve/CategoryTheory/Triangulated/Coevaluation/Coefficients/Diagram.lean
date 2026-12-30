/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Basic
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Diagram
public import Mathlib.CategoryTheory.Linear.Yoneda

/-! # Cohomology of the coefficient complex from any coevaluation diagram -/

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
    (d i : ℤ)

local notation "V" => coevaluationCoefficients R E d

variable [(shiftFunctor C (d - i)).Linear R]

/-- Recover cohomology in degree i from the third vertex of the coevaluation
triangle. The shift is -(d-i), since the coefficient is shifted back by d. -/
def diagramCoefficientHomologyIso :
    T ⋙ Triangle.π₃ ⋙ shiftFunctor C (-(d - i)) ⋙ (linearCoyoneda R C).obj (.op E) ≅
    (X ⋙ (V)) ⋙ homologyFunctor _ i :=
  NatIso.ofComponents (fun j ↦
    (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso ≪≫
      (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).symm)
    (by
      intro j j' f
      simp only [Functor.comp_map, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc, ← coevaluationCoefficientsHomologyIso_inv_naturality,
        ← Category.assoc, ← Category.assoc]
      apply (cancel_mono (coevaluationCoefficientsHomologyIso R E d (X.obj j') i).inv).mpr
      apply ModuleCat.hom_ext
      ext a b
      exact diagramCoefficientDualEquiv_naturality ho hEnd e hT (d - i) f a b)

@[reassoc (attr := simp)]
lemma diagramCoefficientHomologyIso_hom_app (j : J) :
    (diagramCoefficientHomologyIso ho hEnd e hT d i).hom.app j ≫
        (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).hom =
      (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso.hom := by
  simp [diagramCoefficientHomologyIso]

@[reassoc (attr := simp)]
lemma diagramCoefficientHomologyIso_inv_app (j : J) :
    (coevaluationCoefficientsHomologyIso R E d (X.obj j) i).inv ≫
        (diagramCoefficientHomologyIso ho hEnd e hT d i).inv.app j =
      (diagramCoefficientDualEquiv ho hEnd e hT (d - i) j).toModuleIso.inv := by
  simp [diagramCoefficientHomologyIso]

end CategoryTheory.ObjectProperty
