/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Pullback
import TauCeti.CategoryTheory.Subobject.Limits

/-! # The image of an intermediate subobject in a quotient -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {U V : Subobject M} (h : U ≤ V)

local notation "p" => cokernel.π (Subobject.arrow U)
local notation "a" => Subobject.arrow V ≫ p

private theorem eq_pullback :
    kernelSubobject (factorThruImageSubobject (a)) = (pullback V.arrow).obj U := by
  rw [← kernelSubobject_comp_mono _ (imageSubobject (a)).arrow]
  simp only [imageSubobject_arrow_comp]
  conv_rhs =>
    rw [← mk_arrow U, ← kernelSubobject_cokernel_π_of_isNormalMonoCategory,
      pullback_kernelSubobject]

private def intervalIsCokernel :
    IsColimit (CokernelCofork.ofπ (factorThruImageSubobject (a))
      (ofLE_comp_eq_zero_of_kernelSubobject_eq h _ eq_pullback)) :=
  Abelian.epiIsCokernelOfKernel _ (isLimitKernelForkOfLE h _ eq_pullback)

/-- The quotient V/U is the image of V in M/U. -/
def cokernelOfLEImageIso :
    cokernel (ofLE U V h) ≅ (imageSubobject (V.arrow ≫ cokernel.π U.arrow) : C) :=
  (cokernelIsCokernel _).coconePointUniqueUpToIso (intervalIsCokernel h)

@[reassoc (attr := simp)]
theorem π_cokernelOfLEImageIso_hom :
    cokernel.π (ofLE U V h) ≫ (cokernelOfLEImageIso h).hom =
      factorThruImageSubobject (V.arrow ≫ cokernel.π U.arrow) :=
  (cokernelIsCokernel _).comp_coconePointUniqueUpToIso_hom
    (intervalIsCokernel h) WalkingParallelPair.one

end CategoryTheory.Subobject
