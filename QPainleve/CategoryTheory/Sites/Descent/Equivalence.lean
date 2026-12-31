/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.Precomposition
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete

/-! # Transport of effective descent across equivalent sites -/

public section

open CategoryTheory Bicategory Opposite
open scoped CategoryTheory.Pseudofunctor.StrongTrans

namespace CategoryTheory.Pseudofunctor

variable {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A stack can be tested after reindexing along an equivalence carrying
covering sieves in both directions. -/
theorem isStack_comp_equivalence_iff (e : C ≌ D)
    (h : CoverPreserving J K e.functor) (h' : CoverPreserving K J e.inverse)
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat) :
    (e.inverse.op.toPseudofunctor.comp F).IsStack K ↔ F.IsStack J := by
  refine ⟨fun hF ↦ ?_, fun _ ↦ isStack_comp F h'⟩
  let E := (pullbackCompEquiv e.functor.op e.inverse.op F).symm.trans
    ((F.mapNatIso (NatIso.op e.unitIso)).trans (pullbackIdEquiv F))
  exact (isStack_iff_of_isEquivalence E.hom
    (fun U ↦ E.isEquivalence_hom_app ⟨op U⟩)).mp (isStack_comp _ h)

/-- Descent on an iterated slice can be checked on the slice over the underlying object. -/
theorem isStack_iteratedSlice_iff (J : GrothendieckTopology C) {X : C} (B : Over X)
    (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat) :
    F.IsStack ((J.over X).over B) ↔
      (B.iteratedSliceBackward.op.toPseudofunctor.comp F).IsStack (J.over B.left) := by
  let e := B.iteratedSliceEquiv
  have := e.isDenseSubsite_functor_of_isCocontinuous ((J.over X).over B) (J.over B.left)
  exact (isStack_comp_equivalence_iff e (Functor.IsDenseSubsite.coverPreserving _ _ e.functor)
    (Functor.IsDenseSubsite.coverPreserving _ _ e.inverse) F).symm

end CategoryTheory.Pseudofunctor
