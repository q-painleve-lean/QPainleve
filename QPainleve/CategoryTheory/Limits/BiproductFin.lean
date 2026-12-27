/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts

/-!
# Separating the first summand of a finite biproduct
-/

public noncomputable section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {n : ℕ}
    (F : Fin (n + 1) → C) [HasBiproduct F] [HasBiproduct (fun i : Fin n ↦ F i.succ)]
    [HasBinaryBiproduct (F 0) (⨁ fun i : Fin n ↦ F i.succ)]

/-- A biproduct indexed by a nonempty finite ordinal splits off its first summand. -/
def biproduct.finSuccIso : ⨁ F ≅ F 0 ⊞ (⨁ fun i : Fin n ↦ F i.succ) where
  hom := biproduct.desc (Fin.cons (α := fun i ↦ F i ⟶ _)
    biprod.inl (fun i ↦ biproduct.ι (fun j : Fin n ↦ F j.succ) i ≫ biprod.inr))
  inv := biprod.desc (biproduct.ι F 0)
    (biproduct.desc (fun i : Fin n ↦ biproduct.ι F i.succ))
  hom_inv_id := by
    refine biproduct.hom_ext' _ _ (Fin.cases ?_ fun i ↦ ?_)
    · simp
    · simp
  inv_hom_id := by
    apply biprod.hom_ext'
    · simp
    · refine biproduct.hom_ext' _ _ fun i ↦ ?_
      simp

end CategoryTheory.Limits
