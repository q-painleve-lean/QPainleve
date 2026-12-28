/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic

/-! # Morphisms in a product with a discrete factor -/

public section

namespace CategoryTheory.Discrete

variable {I C : Type*} [Category* C] {X Y : Discrete I × C}
    {P : Prop} (h : P ↔ X.1.as = Y.1.as)

/-- A morphism in a product with a discrete category amounts to a proof
of the equality criterion on indices and a morphism in the other factor. -/
def prodHomEquiv : ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) ≃ PLift P × (X.2 ⟶ Y.2) where
  toFun a := ⟨⟨h.mpr (eq_of_hom a.1)⟩, a.2⟩
  invFun a := ⟨Discrete.Hom.mk (h.mp a.1.down), a.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem prodHomEquiv_snd (a : (X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)) :
    (prodHomEquiv h a).2 = a.2 := by rfl

@[simp] theorem prodHomEquiv_symm_snd (a : PLift P × (X.2 ⟶ Y.2)) :
    ((prodHomEquiv h).symm a).2 = a.2 := by rfl

end CategoryTheory.Discrete
