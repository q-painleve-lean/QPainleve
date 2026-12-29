/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact

/-! # Exactness of the kernel subobject sequence -/

public section

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C] {X Y : C}

/-- The arrow of the kernel subobject gives an exact pair with the original morphism. -/
theorem exact_kernelSubobject_arrow (p : X ⟶ Y) :
    (ShortComplex.mk (kernelSubobject p).arrow p (kernelSubobject_arrow_comp p)).Exact := by
  rw [ShortComplex.exact_iff_image_eq_kernel]
  change imageSubobject (kernelSubobject p).arrow = kernelSubobject p
  rw [imageSubobject_mono, Subobject.mk_arrow]

end CategoryTheory.Limits
