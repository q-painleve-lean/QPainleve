/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.Graded.Basic
public import QPainleve.Algebra.Homology.HomologicalComplex.OfGradedObject

/-! # Realizing graded objects in the derived category -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DerivedCategory

variable (C : Type u) [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- Realize a graded object as the corresponding complex with zero differentials. -/
abbrev ofGradedObject : GradedObject ℤ C ⥤ DerivedCategory C :=
  HomologicalComplex.ofGradedObject C (.up ℤ) ⋙ Q

/-- Graded cohomology is a retraction of realization over every abelian category. -/
def ofGradedObjectCompGradedHomologyFunctorIso :
    ofGradedObject C ⋙ gradedHomologyFunctor C ≅ 𝟭 _ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (gradedHomologyFunctorFactors C) ≪≫
    HomologicalComplex.ofGradedObjectCompGradedHomologyFunctorIso C (.up ℤ)

variable (X : GradedObject ℤ C) (i : ℤ)

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_hom_app :
    (ofGradedObjectCompGradedHomologyFunctorIso C).hom.app X i =
      (homologyFunctorFactors C i).hom.app
        ((HomologicalComplex.ofGradedObject C (.up ℤ)).obj X) ≫
      ((HomologicalComplex.graded (.up ℤ) X).XIsoHomologyOfDEqZero i rfl rfl).inv := by
  simp [ofGradedObjectCompGradedHomologyFunctorIso]

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_inv_app :
    (ofGradedObjectCompGradedHomologyFunctorIso C).inv.app X i =
      ((HomologicalComplex.graded (.up ℤ) X).XIsoHomologyOfDEqZero i rfl rfl).hom ≫
        (homologyFunctorFactors C i).inv.app
          ((HomologicalComplex.ofGradedObject C (.up ℤ)).obj X) := by
  simp [ofGradedObjectCompGradedHomologyFunctorIso]

instance : (ofGradedObject C ⋙ gradedHomologyFunctor C).IsEquivalence :=
  Functor.isEquivalence_of_iso (ofGradedObjectCompGradedHomologyFunctorIso C).symm

instance : (ofGradedObject C).Faithful :=
  Functor.Faithful.of_comp _ (gradedHomologyFunctor C)

instance : (gradedHomologyFunctor C).EssSurj where
  mem_essImage X := ⟨_, ⟨(ofGradedObjectCompGradedHomologyFunctorIso C).app X⟩⟩

end DerivedCategory
