/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison.Naturality
public import QPainleve.CategoryTheory.Bicategory.Equivalence.Comparison.Pasting
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Functoriality of simultaneous changes of presentations -/

public section

open CategoryTheory Bicategory leftAdjointSquare
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Bicategory.Equivalence

variable {I B : Type*} [Bicategory I] [Bicategory B]
    {A D E : I → B} {w z y : B} (e : ∀ i, A i ≌ w) (d : ∀ i, D i ≌ z)
    (t : ∀ i, A i ⟶ D i) (h : w ⟶ z) (p : ∀ i, t i ≫ (d i).hom ≅ (e i).hom ≫ h)

/-- Identity changes act by the identity strong transformation. -/
@[simp] theorem comparisonMap_id :
    comparisonMap e e (fun i ↦ 𝟙 (A i)) (𝟙 w)
      (fun i ↦ λ_ (e i).hom ≪≫ (ρ_ (e i).hom).symm) = 𝟙 (comparison e) := by
  refine Pseudofunctor.StrongTrans.ext (fun i ↦ rfl) ?_
  intro i j f
  exact heq_of_eq (comparisonSquare_id (e i) (e j))

/-- Changing all presentations twice agrees with changing them by the
pasted squares, including the naturality isomorphisms. -/
theorem comparisonMap_vcompIso (r : ∀ i, E i ≌ y)
    (u : ∀ i, D i ⟶ E i) (k : z ⟶ y) (q : ∀ i, u i ≫ (r i).hom ≅ (d i).hom ≫ k) :
    comparisonMap e r (fun i ↦ t i ≫ u i) (h ≫ k) (fun i ↦ vcompIso (p i) (q i)) =
      comparisonMap e d t h p ≫ comparisonMap d r u k q := by
  refine Pseudofunctor.StrongTrans.ext (fun i ↦ rfl) ?_
  intro i j f
  apply heq_of_eq
  apply Iso.ext
  exact comparisonSquare_vcompIso (p i) (p j) (q i) (q j)

end CategoryTheory.Bicategory.Equivalence
