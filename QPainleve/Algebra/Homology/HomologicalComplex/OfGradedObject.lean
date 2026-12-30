/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.HomologicalComplex.ZeroDifferential

/-! # Graded objects as complexes with zero differentials -/

public noncomputable section

open CategoryTheory Category Limits

universe v u

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)

/-- Regard a graded object as a complex with zero differentials. -/
abbrev ofGradedObject : GradedObject ι C ⥤ HomologicalComplex C c where
  obj X := graded c X
  map f := gradedMap c f
  map_id X := gradedMap_id c X
  map_comp f g := (gradedMap_comp c f g).symm

/-- Maps between complexes with zero differentials are arbitrary graded maps. -/
def fullyFaithfulOfGradedObject : (ofGradedObject C c).FullyFaithful where
  preimage f := f.f
  map_preimage f := HomologicalComplex.hom_ext _ _ (gradedMap_f c f.f)
  preimage_map f := GradedObject.hom_ext _ _ (gradedMap_f c f)

instance : (ofGradedObject C c).Full := (fullyFaithfulOfGradedObject C c).full
instance : (ofGradedObject C c).Faithful := (fullyFaithfulOfGradedObject C c).faithful

variable [CategoryWithHomology C]

/-- Graded homology is a left inverse to equipping a graded object with zero differentials. -/
def ofGradedObjectCompGradedHomologyFunctorIso :
    ofGradedObject C c ⋙ gradedHomologyFunctor C c ≅ 𝟭 (GradedObject ι C) :=
  (NatIso.ofComponents (F := 𝟭 (GradedObject ι C))
    (G := ofGradedObject C c ⋙ gradedHomologyFunctor C c)
    (fun X ↦ GradedObject.isoMk _ _ fun i ↦ (graded c X).XIsoHomologyOfDEqZero i rfl rfl)
    fun {X Y} f ↦ GradedObject.hom_ext _ _ fun i ↦ by
      have h := XIsoHomologyOfDEqZero_hom_naturality (gradedMap c f) i rfl rfl rfl rfl
      rw [gradedMap_f] at h
      exact h).symm

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_hom_app (X : GradedObject ι C) (i : ι) :
    (ofGradedObjectCompGradedHomologyFunctorIso C c).hom.app X i =
      ((graded c X).XIsoHomologyOfDEqZero i rfl rfl).inv := by rfl

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_inv_app (X : GradedObject ι C) (i : ι) :
    (ofGradedObjectCompGradedHomologyFunctorIso C c).inv.app X i =
      ((graded c X).XIsoHomologyOfDEqZero i rfl rfl).hom := by rfl

end HomologicalComplex
