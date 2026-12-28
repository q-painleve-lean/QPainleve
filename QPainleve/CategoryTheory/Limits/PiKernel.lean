/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Products.Kernels

/-! # Kernels of product maps -/

public noncomputable section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {I : Type*}
    {X Y : I → C} (f : ∀ i, X i ⟶ Y i) [∀ i, HasKernel (f i)]
    [HasProduct X] [HasProduct Y] [HasProduct fun i ↦ kernel (f i)]
    [HasKernel (Pi.map f)]

/-- Products commute with kernels. No exactness of products on the right is needed. -/
def piKernelIso : (∏ᶜ fun i ↦ kernel (f i)) ≅ kernel (Pi.map f) :=
  (productIsProduct fun i ↦ kernel (f i)).conePointUniqueUpToIso
    (TauCeti.isLimitFanMkKernelFork (fun i ↦ kernelIsKernel (f i))
      (productIsProduct X) (productIsProduct Y) (g := Pi.map f)
      (fun i ↦ Pi.map_π f i) (kernelIsKernel (Pi.map f))
      (fun i ↦ kernel.map (Pi.map f) (f i) (Pi.π X i) (Pi.π Y i) (Pi.map_π f i))
      (fun i ↦ by simp))

@[reassoc (attr := simp)]
theorem piKernelIso_inv_π_ι (i : I) :
    (piKernelIso f).inv ≫ Pi.π _ i ≫ kernel.ι (f i) = kernel.ι (Pi.map f) ≫ Pi.π X i := by
  rw [← Category.assoc]
  unfold piKernelIso
  erw [IsLimit.conePointUniqueUpToIso_inv_comp (productIsProduct fun i ↦ kernel (f i)) _ ⟨i⟩]
  simp

@[reassoc (attr := simp)]
theorem piKernelIso_hom_ι :
    (piKernelIso f).hom ≫ kernel.ι (Pi.map f) = Pi.map fun i ↦ kernel.ι (f i) := by
  rw [← cancel_epi (piKernelIso f).inv, Iso.inv_hom_id_assoc]
  ext i
  simp

end CategoryTheory.Limits
