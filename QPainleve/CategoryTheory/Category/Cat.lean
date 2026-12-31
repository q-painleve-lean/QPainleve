/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Category.Cat

/-! # Extensionality for natural isomorphisms in `Cat` -/

public section

universe v u

namespace CategoryTheory.Cat

/-- Natural isomorphisms in `Cat` with equal source and target functors are heterogeneously
equal if the components of their forward transformations are heterogeneously equal. -/
theorem iso₂_hext {C D : Cat.{v, u}} {F F' G G' : C ⟶ D}
    (hF : F = F') (hG : G = G') {α : F ≅ G} {β : F' ≅ G'}
    (h : ∀ X : C, α.hom.toNatTrans.app X ≍ β.hom.toNatTrans.app X) : α ≍ β := by
  subst hF hG
  exact heq_of_eq (Iso.ext (Hom₂.ext (NatTrans.ext (funext fun X ↦ eq_of_heq (h X)))))

end CategoryTheory.Cat
