/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Comparing cokernels when a presentation changes by an epimorphism -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.Exact

variable {C : Type*} [Category* C] [Preadditive C] [Balanced C]
    {S T : ShortComplex C} (hS : S.Exact) (hT : T.Exact) [Epi S.g] [Epi T.g]
    (a : S.X₁ ⟶ T.X₁) [Epi a] (b : S.X₂ ≅ T.X₂) (w : S.f ≫ b.hom = a ≫ T.f)

/-- A commuting square between presentations with an epimorphism on the first
terms and an isomorphism on the second induces an isomorphism on the quotients. -/
def iso₃OfEpi : S.X₃ ≅ T.X₃ where
  hom := hS.desc (b.hom ≫ T.g) (by rw [← Category.assoc, w, Category.assoc, T.zero, comp_zero])
  inv := hT.desc (b.inv ≫ S.g) (by
    rw [← cancel_epi a, comp_zero, ← Category.assoc, ← w]
    simp)
  hom_inv_id := by
    rw [← cancel_epi S.g, g_desc_assoc, Category.assoc, g_desc]
    simp
  inv_hom_id := by
    rw [← cancel_epi T.g, g_desc_assoc, Category.assoc, g_desc]
    simp

@[reassoc (attr := simp)]
theorem g_iso₃OfEpi_hom :
    S.g ≫ (hS.iso₃OfEpi hT a b w).hom = b.hom ≫ T.g :=
  hS.g_desc _ _

@[reassoc (attr := simp)]
theorem g_iso₃OfEpi_inv :
    T.g ≫ (hS.iso₃OfEpi hT a b w).inv = b.inv ≫ S.g :=
  hT.g_desc _ _

end CategoryTheory.ShortComplex.Exact
