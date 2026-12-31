/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.CoverPreserving

/-! # Restriction of separated presheaves -/

public section

namespace CategoryTheory.CoverPreserving

open Opposite

/-- A cover-preserving functor restricts separated presheaves to separated
presheaves. No preservation of overlaps is needed for uniqueness. -/
theorem isSeparated {C D : Type*} [Category* C] [Category* D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : C ⥤ D}
    (hH : CoverPreserving J K H) {G : Dᵒᵖ ⥤ Type*} (hG : Presieve.IsSeparated K G) :
    Presieve.IsSeparated J (H.op ⋙ G) := by
  intro X S hs z a b ha hb
  apply (hG _ (hH.cover_preserve hs)).ext
  rintro Y f ⟨Z, g, i, hg, rfl⟩
  rw [op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
  exact congrArg (G.map i.op) ((ha g hg).trans (hb g hg).symm)

end CategoryTheory.CoverPreserving
