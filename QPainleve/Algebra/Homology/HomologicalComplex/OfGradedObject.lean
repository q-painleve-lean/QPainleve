/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-! # Graded objects as complexes with zero differentials -/

public section

open CategoryTheory Category Limits

universe v u

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [HasZeroMorphisms C] {ι : Type*} (c : ComplexShape ι)

/-- Regard a graded object as a complex with zero differentials. -/
def ofGradedObject : GradedObject ι C ⥤ HomologicalComplex C c where
  obj X := { X := X, d := fun _ _ ↦ 0 }
  map f := { f := f }

/-- Maps between complexes with zero differentials are arbitrary graded maps. -/
def fullyFaithfulOfGradedObject : (ofGradedObject C c).FullyFaithful where
  preimage f := f.f
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (ofGradedObject C c).Full := (fullyFaithfulOfGradedObject C c).full
instance : (ofGradedObject C c).Faithful := (fullyFaithfulOfGradedObject C c).faithful

variable {C}

@[simp] lemma ofGradedObject_obj_X (X : GradedObject ι C) (i : ι) :
    ((ofGradedObject C c).obj X).X i = X i := by rfl

@[simp] lemma ofGradedObject_obj_d (X : GradedObject ι C) (i j : ι) :
    ((ofGradedObject C c).obj X).d i j = 0 := by rfl

@[simp] lemma ofGradedObject_map_f {X Y : GradedObject ι C} (f : X ⟶ Y) (i : ι) :
    ((ofGradedObject C c).map f).f i =
      eqToHom (ofGradedObject_obj_X c X i) ≫ f i ≫
        eqToHom (ofGradedObject_obj_X c Y i).symm := by
  exact (Category.id_comp _).symm.trans (congrArg (𝟙 _ ≫ ·) (Category.comp_id _).symm)

instance (X : GradedObject ι C) (i : ι) : ((ofGradedObject C c).obj X).HasHomology i := by
  apply ShortComplex.hasHomology_of_zeros

/-- Homology of a complex with zero differentials recovers each graded piece. -/
noncomputable def ofGradedObjectHomologyIso (X : GradedObject ι C) (i : ι) :
    ((ofGradedObject C c).obj X).homology i ≅ X i :=
  (((ofGradedObject C c).obj X).isoHomologyπ _ i rfl rfl).symm ≪≫
    ((ofGradedObject C c).obj X).iCyclesIso i _ rfl rfl

@[reassoc (attr := simp)]
lemma homologyπ_ofGradedObjectHomologyIso_hom (X : GradedObject ι C) (i : ι) :
    ((ofGradedObject C c).obj X).homologyπ i ≫ (ofGradedObjectHomologyIso c X i).hom =
      ((ofGradedObject C c).obj X).iCycles i ≫ eqToHom (ofGradedObject_obj_X c X i) := by
  let e := ((ofGradedObject C c).obj X).isoHomologyπ _ i rfl rfl
  exact (e.hom_inv_id_assoc _).trans (Category.comp_id _).symm

@[reassoc (attr := simp)]
lemma ofGradedObjectHomologyIso_hom_naturality {X Y : GradedObject ι C} (f : X ⟶ Y) (i : ι) :
    homologyMap ((ofGradedObject C c).map f) i ≫ (ofGradedObjectHomologyIso c Y i).hom =
      (ofGradedObjectHomologyIso c X i).hom ≫ f i := by
  simp [← cancel_epi (((ofGradedObject C c).obj X).homologyπ i)]

@[reassoc (attr := simp)]
lemma ofGradedObjectHomologyIso_inv_naturality {X Y : GradedObject ι C} (f : X ⟶ Y) (i : ι) :
    f i ≫ (ofGradedObjectHomologyIso c Y i).inv =
      (ofGradedObjectHomologyIso c X i).inv ≫ homologyMap ((ofGradedObject C c).map f) i := by
  simp [← cancel_mono (ofGradedObjectHomologyIso c Y i).hom]

variable (C) [CategoryWithHomology C]

/-- Graded homology is a left inverse to equipping a graded object with zero differentials. -/
noncomputable def ofGradedObjectCompGradedHomologyFunctorIso :
    ofGradedObject C c ⋙ gradedHomologyFunctor C c ≅ 𝟭 (GradedObject ι C) :=
  NatIso.ofComponents (fun X ↦ GradedObject.isoMk _ _ (ofGradedObjectHomologyIso c X))
    fun f ↦ GradedObject.hom_ext _ _ (ofGradedObjectHomologyIso_hom_naturality c f)

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_hom_app (X : GradedObject ι C) (i : ι) :
    (ofGradedObjectCompGradedHomologyFunctorIso C c).hom.app X i =
      (ofGradedObjectHomologyIso c X i).hom := by rfl

@[simp]
lemma ofGradedObjectCompGradedHomologyFunctorIso_inv_app (X : GradedObject ι C) (i : ι) :
    (ofGradedObjectCompGradedHomologyFunctorIso C c).inv.app X i =
      (ofGradedObjectHomologyIso c X i).inv := by rfl

end HomologicalComplex
