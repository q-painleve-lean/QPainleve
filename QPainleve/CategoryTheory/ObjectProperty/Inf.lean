/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Kernels

/-! # Kernels and cokernels in intersections of full subcategories -/

public section

open CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasZeroMorphisms C] (P Q : ObjectProperty C)

instance [P.IsClosedUnderKernels] [Q.IsClosedUnderKernels] :
    (P ⊓ Q).IsClosedUnderKernels where
  kernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact ⟨P.prop_of_isLimit_kernelFork hk hX.1 hY.1,
      Q.prop_of_isLimit_kernelFork hk hX.2 hY.2⟩

instance [P.IsClosedUnderCokernels] [Q.IsClosedUnderCokernels] :
    (P ⊓ Q).IsClosedUnderCokernels where
  cokernels_le := by
    rintro _ ⟨f, k, hk, hX, hY⟩
    exact ⟨P.prop_of_isColimit_cokernelCofork hk hX.1 hY.1,
      Q.prop_of_isColimit_cokernelCofork hk hX.2 hY.2⟩

end CategoryTheory.ObjectProperty
