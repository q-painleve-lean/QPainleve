/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison
public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison.Square

/-! # Naturality of comparison in simultaneous changes of presentations -/

public section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Equivalence

variable {I B : Type*} [Bicategory I] [Bicategory B]
    {A D : I → B} {w z : B} (e : ∀ i, A i ≌ w) (d : ∀ i, D i ≌ z)
    (t : ∀ i, A i ⟶ D i) (h : w ⟶ z) (p : ∀ i, t i ≫ (d i).hom ≅ (e i).hom ≫ h)

/-- Compatible changes of the presentations and their common target
give a strong transformation between the comparison pseudofunctors. -/
-- The components must reduce when comparing different pastings.
@[expose, simps app naturality]
def comparisonMap : comparison e ⟶ comparison d where
  app := t
  naturality {i j} _ := comparisonSquare (p i) (p j)
  naturality_naturality := by
    intros
    dsimp [comparison]
    simp only [id_whiskerRight, whiskerLeft_id]
    erw [Category.id_comp, Category.comp_id]
  naturality_id i := comparisonSquare_unit (p i)
  naturality_comp {i j k} _ _ := by
    suffices hcomp :
        (comparisonSquare (p i) (p k)).hom ≫
          t i ◁ (contractIso (d i).hom (d j).counit (d k).inv).inv =
        (contractIso (e i).hom (e j).counit (e k).inv).inv ▷ t k ≫
          (α_ _ _ _).hom ≫ ((e i).hom ≫ (e j).inv) ◁ (comparisonSquare (p j) (p k)).hom ≫
          (α_ _ _ _).inv ≫ (comparisonSquare (p i) (p j)).hom ▷ ((d j).hom ≫ (d k).inv) ≫
          (α_ _ _ _).hom from hcomp
    rw [← cancel_epi ((contractIso (e i).hom (e j).counit (e k).inv).hom ▷ t k),
      ← cancel_mono (t i ◁ (contractIso (d i).hom (d j).counit (d k).inv).hom)]
    simp only [Category.assoc, whiskerLeft_inv_hom, Category.comp_id,
      hom_inv_whiskerRight_assoc]
    simp only [comparisonSquare_hom, contractIso_hom_eq_contract]
    exact ((e j).adj.hcomp_contract (d j).adj (p i).inv (p j)
      (mateEquiv (e k).adj (d k).adj (p k).hom)).symm

end CategoryTheory.Bicategory.Equivalence
