/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Vertical pasting of invertible squares -/

public section

namespace CategoryTheory.Bicategory.leftAdjointSquare

variable {B : Type*} [Bicategory B] {a b c d e f : B}
    {t : a ⟶ c} {u : c ⟶ e} {h : b ⟶ d} {k : d ⟶ f}
    {l : a ⟶ b} {m : c ⟶ d} {n : e ⟶ f}
    (p : t ≫ m ≅ l ≫ h) (q : u ≫ n ≅ m ≫ k)

/-- Vertical pasting of invertible squares, with the same orientation as
`leftAdjointSquare.vcomp`. -/
@[expose] def vcompIso : (t ≫ u) ≫ n ≅ l ≫ h ≫ k :=
  α_ _ _ _ ≪≫ whiskerLeftIso t q ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso p k ≪≫ α_ _ _ _

@[simp] theorem vcompIso_hom : (vcompIso p q).hom = vcomp p.hom q.hom := rfl

@[simp] theorem vcompIso_inv : (vcompIso p q).inv =
    (α_ l h k).inv ≫ p.inv ▷ k ≫ (α_ t m k).hom ≫ t ◁ q.inv ≫ (α_ t u n).inv := by
  simp [vcompIso]

end CategoryTheory.Bicategory.leftAdjointSquare
