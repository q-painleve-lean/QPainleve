/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Equivalence.Contraction
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Comparisons of equivalent presentations of a common object

The indexing bicategory can in particular be the locally discrete bicategory
of the codiscrete category of presentations. All parallel paths are compared
through the same object. The composition constraint contracts a single counit.
-/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.Equivalence

variable {I B : Type*} [Bicategory I] [Bicategory B]
    {A : I → B} {w : B} (e : ∀ i, A i ≌ w)

/-- Compare the presentations through the common object `w`. The two
triangle identities control repetitions and interchange controls four indices. -/
-- Expose the object and arrow assignments for the types of the comparison squares.
@[expose, simps obj map map₂ mapId mapComp]
def comparison : I ⥤ᵖ B where
  obj := A
  map {i j} _ := (e i).hom ≫ (e j).inv
  map₂ _ := 𝟙 _
  mapId i := (e i).unit.symm
  mapComp {i j k} _ _ := (contractIso (e i).hom (e j).counit (e k).inv).symm
  map₂_whisker_left := by intros; simp
  map₂_whisker_right := by intros; simp
  map₂_associator := by
    intro i j k l f g h
    dsimp
    rw [← contractIso_assoc]
    simp
  map₂_left_unitor := by
    intro i j f
    dsimp
    rw [← unit_contractIso (e i) (e j).inv]
    simp
  map₂_right_unitor := by
    intro i j f
    dsimp
    rw [← whisker_unit_contractIso (e i).hom (e j)]
    simp

/-- Every transition is the underlying arrow of the composite equivalence. -/
theorem comparison_map_eq {i j : I} (f : i ⟶ j) :
    (comparison e).map f = ((e i).trans (e j).symm).hom := by
  rfl

end CategoryTheory.Bicategory.Equivalence
