/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Vertex detection on subobjects of diagrams with injections -/

public section

open CategoryTheory Limits

namespace CategoryTheory.ObjectProperty.FullSubcategory

variable {J C : Type*} [Category* J] [Category* C] [HasZeroObject C] [HasZeroMorphisms C]
    [HasPullbacks C]
    {P : ObjectProperty (J ⥤ C)} [P.ι.PreservesMonomorphisms]
    {Y A : P.FullSubcategory}

/-- If each vertex of the target injects into a fixed vertex, vanishing there
detects zero on its subobjects. No detection hypothesis on quotients is needed. -/
theorem isZero_iff_isZero_obj_of_mono (f : A ⟶ Y) [Mono f] (w : J)
    (hi : ∀ a : J, ∃ g : a ⟶ w, Mono (Y.obj.map g)) :
    IsZero A ↔ IsZero (A.obj.obj w) := by
  refine ⟨fun h ↦ (P.ι ⋙ (evaluation J C).obj w).map_isZero h, fun h ↦ ?_⟩
  apply IsZero.of_full_of_faithful_of_isZero P.ι
  apply (CategoryTheory.Functor.isZero_iff A.obj).mpr
  intro a
  obtain ⟨g, hg⟩ := hi a
  have : Mono f.hom := P.ι.map_mono f
  have : Mono (A.obj.map g) := mono_of_mono_fac (f.hom.naturality g)
  exact h.of_mono (A.obj.map g)

end CategoryTheory.ObjectProperty.FullSubcategory
