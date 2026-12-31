/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Discrete.EssImage

/-! # Comparing fully faithful families over a presheaf of sets -/

public section

open CategoryTheory Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe w' w v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {E : Cᵒᵖ ⥤ Type w}
    {X Y : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, max w w'}}
    (p : X ⟶ ofPresheaf.{w'} E) (q : Y ⟶ ofPresheaf.{w'} E)

/-- Two fully faithful families over a presheaf are equivalent over that
presheaf precisely when they define the same subpresheaf. -/
theorem essImage_eq_iff_exists_equivalence
    [∀ i, (p.app i).toFunctor.Full] [∀ i, (p.app i).toFunctor.Faithful]
    [∀ i, (q.app i).toFunctor.Full] [∀ i, (q.app i).toFunctor.Faithful] :
    p.essImage = q.essImage ↔ ∃ e : Bicategory.Equivalence X Y, e.hom ≫ q = p := by
  constructor
  · intro h
    obtain ⟨e, he⟩ : ∃ e : Bicategory.Equivalence Y (ofPresheaf.{w'} p.essImage.toFunctor),
        e.hom ≫ ofPresheafMap p.essImage.ι = q := by
      rw [h]
      exact ⟨q.toEssImage.equivalenceOfIsEquivalence, eq_of_iso_of_isDiscrete q.toEssImageCompι⟩
    refine ⟨p.toEssImage.equivalenceOfIsEquivalence.trans e.symm, ?_⟩
    change (p.toEssImage ≫ e.inv) ≫ q = p
    rw [← he]
    apply eq_of_iso_of_isDiscrete
    exact (α_ _ _ _) ≪≫ whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
      whiskerRightIso e.counit _ ≪≫ λ_ _) ≪≫ p.toEssImageCompι
  · rintro ⟨e, he⟩
    have : ∀ i, (e.hom.app i).toFunctor.EssSurj := fun i ↦ (e.isEquivalence_hom_app i).essSurj
    rw [← he, essImage_comp_of_essSurj]

end CategoryTheory.Pseudofunctor.StrongTrans
