/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # Detecting equivalences of fully faithful families -/

public section

open CategoryTheory Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{v, u}} (η : F ⟶ G)

/-- A fully faithful strong transformation extends to an equivalence
exactly when each component is essentially surjective. -/
theorem exists_equivalence_iff_forall_essSurj
    [∀ i, (η.app i).toFunctor.Full] [∀ i, (η.app i).toFunctor.Faithful] :
    (∃ e : Bicategory.Equivalence F G, e.hom = η) ↔ ∀ i, (η.app i).toFunctor.EssSurj := by
  constructor
  · rintro ⟨e, rfl⟩ i
    exact (e.isEquivalence_hom_app i).essSurj
  · intro hs
    have : ∀ i, (η.app i).toFunctor.IsEquivalence := fun i ↦
      ⟨inferInstance, inferInstance, hs i⟩
    exact ⟨η.equivalenceOfIsEquivalence, rfl⟩

end CategoryTheory.Pseudofunctor.StrongTrans
