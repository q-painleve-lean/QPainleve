/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Functors on costructured arrows
-/

public noncomputable section

open CategoryTheory

/-- Postcomposition by a mono induces a fully faithful functor on costructured arrows. -/
def CategoryTheory.CostructuredArrow.mapFullyFaithful {C D : Type*} [Category* C] [Category* D]
    {S : C ⥤ D} {T T' : D} (m : T ⟶ T') [Mono m] :
    (CostructuredArrow.map (S := S) m).FullyFaithful where
  preimage {A B} g := CostructuredArrow.homMk g.left ((cancel_mono m).mp (by
    erw [Category.assoc]
    exact CostructuredArrow.w g))
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- The arrow lifted through a monomorphism has the original source component. -/
@[simp] theorem CategoryTheory.CostructuredArrow.mapFullyFaithful_preimage_left
    {C D : Type*} [Category* C] [Category* D] {S : C ⥤ D}
    {T T' : D} (m : T ⟶ T') [Mono m] {A B : CostructuredArrow S T}
    (g : (CostructuredArrow.map m).obj A ⟶ (CostructuredArrow.map m).obj B) :
    ((CostructuredArrow.mapFullyFaithful m).preimage g).left = g.left := by rfl

/-- Replacing a functor by a naturally isomorphic one preserves equivalences
obtained by projecting a costructured arrow and retaining an auxiliary factor. -/
theorem CategoryTheory.CostructuredArrow.isEquivalence_proj_prod_comp_of_iso
    {C D B E : Type*} [Category* C] [Category* D] [Category* B] [Category* E]
    {F G : C ⥤ D} (e : F ≅ G) (d : D) (A : C × B ⥤ E)
    (h : ((CostructuredArrow.proj G d).prod (𝟭 B) ⋙ A).IsEquivalence) :
    ((CostructuredArrow.proj F d).prod (𝟭 B) ⋙ A).IsEquivalence := by
  let t := (CostructuredArrow.mapNatIso (T := d) e).prod
    (CategoryTheory.Equivalence.refl (C := B))
  exact CategoryTheory.Functor.isEquivalence_trans t.functor
    ((CostructuredArrow.proj G d).prod (𝟭 B) ⋙ A)

/-- After a full functor, the essential image of the projection still detects
the existence of an arrow to the chosen object. -/
theorem CategoryTheory.CostructuredArrow.mem_essImage_proj_comp_iff
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (F : C ⥤ D) (L : D) (Q : C ⥤ E) [Q.Full] (X : C) :
    (CostructuredArrow.proj F L ⋙ Q).essImage (Q.obj X) ↔ Nonempty (F.obj X ⟶ L) := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨f, _⟩ := Q.map_surjective (X := X) (Y := Z.left) e.inv
    exact ⟨F.map f ≫ Z.hom⟩
  · rintro ⟨b⟩
    exact ⟨CostructuredArrow.mk b, ⟨Iso.refl _⟩⟩
