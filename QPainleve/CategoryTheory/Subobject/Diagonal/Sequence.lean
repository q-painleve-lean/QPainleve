/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.ProductMap

/-! # Exactness for three nested families of subobjects -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}

variable {I : Type*} [HasProductsOfShape I C] {U V W : I → Subobject M}
    (h : U ≤ V) (k : V ≤ W)

local notation "a" => intervalProductMap h (le_trans h k) le_rfl k
local notation "b" => intervalProductMap (le_trans h k) k h le_rfl

@[simp]
theorem intervalProductMap_zero : intervalProductMap h k h k = 0 := by
  rw [← cancel_mono ((intervalProductIso k).hom ≫ kernel.ι _)]
  simp

/-- The product of V/U is the kernel of the projection from the product
of W/U to the product of W/V. This holds even for infinite families. -/
def intervalProductMapIsKernel :
    IsLimit (KernelFork.ofι (a) (show (a) ≫ (b) = 0 by simp)) := by
  refine KernelFork.IsLimit.ofι' _ _ fun x hx ↦ ?_
  have hz : (x ≫ (intervalProductIso (le_trans h k)).hom ≫ kernel.ι _) ≫
      quotientProductProjection h = 0 := by
    rw [Category.assoc, Category.assoc, ← intervalProductMap_comp_intervalProductIso_hom_ι
      (le_trans h k) k h le_rfl, ← Category.assoc, hx, zero_comp]
  refine ⟨kernel.lift _ _ hz ≫ (intervalProductIso h).inv, ?_⟩
  rw [← cancel_mono ((intervalProductIso (le_trans h k)).hom ≫ kernel.ι _)]
  simp

end CategoryTheory.Subobject
