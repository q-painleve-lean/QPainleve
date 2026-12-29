/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Descent along a fully faithful transformation with local image -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) (J : GrothendieckTopology C)

/-- A fully faithful subproblem of a stack is a stack if membership in the
essential image is local. No identification with a literal full subcategory
is required, in particular after a change of indexing category. -/
theorem isStack_of_isLocal_essImage (ff : ∀ X : C, (η.app ⟨op X⟩).toFunctor.FullyFaithful)
    (h : η.essImageObjectProperty.IsLocal J) [G.IsStack J] : F.IsStack J :=
  .of_isStackFor fun S R hR ↦ (isStackFor_iff _ _).2 <| by
    have := (G.isStackFor' R hR).isEquivalence
    refine η.isEquivalence_toDescentData_of_essImage _ ff fun z hz ↦ ?_
    have hh := h.prop_of_covering (M := z) hR
    simp only [essImageObjectProperty_prop] at hh
    exact hh fun V f hf ↦ hz ⟨Over.mk f, hf⟩

end CategoryTheory.Pseudofunctor.StrongTrans
