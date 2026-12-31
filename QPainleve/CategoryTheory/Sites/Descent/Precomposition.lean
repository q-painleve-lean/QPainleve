/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Over
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Descent along composites of indexing functors -/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    (H : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat)

/-- Changing the indexing functor by a natural isomorphism preserves and
reflects the stack property on the testing site. -/
theorem isStack_comp_iff_of_iso {F G : D ⥤ C} (e : F ≅ G) (J : GrothendieckTopology D) :
    (F.op.toPseudofunctor.comp H).IsStack J ↔ (G.op.toPseudofunctor.comp H).IsStack J :=
  let a := H.mapNatIso (NatIso.op e.symm)
  isStack_iff_of_isEquivalence a.hom (fun U ↦ a.isEquivalence_hom_app ⟨op U⟩)

/-- Reindexing successively or along the composite gives the same descent criterion. -/
theorem isStack_comp_comp_iff (F : E ⥤ D) (G : D ⥤ C) (J : GrothendieckTopology E) :
    (F.op.toPseudofunctor.comp (G.op.toPseudofunctor.comp H)).IsStack J ↔
      ((F ⋙ G).op.toPseudofunctor.comp H).IsStack J :=
  let e := pullbackCompEquiv F.op G.op H
  (isStack_iff_of_isEquivalence e.hom (fun U ↦ e.isEquivalence_hom_app ⟨op U⟩)).symm

/-- If reindexing along `G` gives a stack, any diagram naturally isomorphic
to the restriction of `G` to a slice gives a stack on that slice. -/
theorem isStack_comp_of_iso_forget_comp {B : D} {G : D ⥤ C} {F : Over B ⥤ C}
    (e : F ≅ Over.forget B ⋙ G) (J : GrothendieckTopology D)
    [(G.op.toPseudofunctor.comp H).IsStack J] :
    (F.op.toPseudofunctor.comp H).IsStack (J.over B) := by
  rw [H.isStack_comp_iff_of_iso e, ← H.isStack_comp_comp_iff]
  exact isStack_over (G.op.toPseudofunctor.comp H) B J

end CategoryTheory.Pseudofunctor
