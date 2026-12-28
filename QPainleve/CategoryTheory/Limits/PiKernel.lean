/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-! # Kernels of product maps -/

public noncomputable section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I : Type*}
    {X Y : I → C} (f : ∀ i, X i ⟶ Y i) [∀ i, HasKernel (f i)]
    [HasProduct X] [HasProduct Y] [HasProduct fun i ↦ kernel (f i)]
    [HasKernel (Pi.map f)]

/-- Products commute with kernels. No exactness of products on the right is needed. -/
def piKernelIso : (∏ᶜ fun i ↦ kernel (f i)) ≅ kernel (Pi.map f) where
  hom := kernel.lift _ (Pi.map fun i ↦ kernel.ι (f i)) (by ext i; simp)
  inv := Pi.lift fun i ↦ kernel.lift _ (kernel.ι (Pi.map f) ≫ Pi.π X i)
    (by rw [Category.assoc, ← Pi.map_π, kernel.condition_assoc, zero_comp])
  hom_inv_id := by
    ext i : 1
    rw [← cancel_mono (kernel.ι (f i))]
    simp
  inv_hom_id := by
    rw [← cancel_mono (kernel.ι _)]
    ext i
    simp

@[reassoc (attr := simp)]
theorem piKernelIso_hom_ι :
    (piKernelIso f).hom ≫ kernel.ι (Pi.map f) = Pi.map fun i ↦ kernel.ι (f i) := by
  rw [piKernelIso, kernel.lift_ι]

end CategoryTheory.Limits
