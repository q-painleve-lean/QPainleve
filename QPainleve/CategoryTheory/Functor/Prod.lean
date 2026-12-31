/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Products.Basic

/-! # The essential image of a pair of functors -/

public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] (F : C ⥤ D) (G : C ⥤ E)

/-- If the first component detects the isomorphism class of an object,
its image determines the isomorphism class of the second component. -/
theorem mem_essImage_prod'_iff (X : C) (Y : E)
    (h : ∀ Z, Nonempty (F.obj Z ≅ F.obj X) → Nonempty (Z ≅ X)) :
    (F.prod' G).essImage (F.obj X, Y) ↔ Nonempty (G.obj X ≅ Y) := by
  constructor
  · rintro ⟨Z, ⟨e⟩⟩
    obtain ⟨a⟩ := h Z ⟨(Prod.fst D E).mapIso e⟩
    exact ⟨(G.mapIso a).symm ≪≫ (Prod.snd D E).mapIso e⟩
  · rintro ⟨e⟩
    exact ⟨X, ⟨(Iso.refl _).prod e⟩⟩

end CategoryTheory.Functor
