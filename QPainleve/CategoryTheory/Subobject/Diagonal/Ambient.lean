/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
import QPainleve.CategoryTheory.Abelian.Pushout
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Kernel

/-! # The interval computation as a pullback of the diagonal -/

public noncomputable section

open CategoryTheory.Limits

universe w

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] [HasCoproducts.{w} C] {M : C}

variable {I : Type*} [HasProductsOfShape I C]
    {U V : I → Subobject M} (h : U ≤ V)

local notation "j" => Iso.hom (intervalProductIso h) ≫ kernel.ι (quotientProductProjection h)

/-- The interval target is the kernel of projection onto the larger subobjects'
quotient product. -/
def intervalProductIsKernel :
    IsLimit (KernelFork.ofι (j) (show (j) ≫ quotientProductProjection h = 0 by simp)) :=
  kernel.isoKernel _ _ (intervalProductIso h) rfl

/-- The diagonal at U pulls back along the inclusion of interval products
to the differential computing the finite interval. -/
theorem isPullback_quotientDiagonal :
    IsPullback (⨅ i, V i : Subobject M).arrow (intervalRestriction h) (quotientDiagonal U)
      (j) := by
  have he : kernelSubobject (quotientDiagonal U ≫ quotientProductProjection h) = ⨅ i, V i := by
    rw [quotientDiagonal_projection, kernelSubobject_quotientDiagonal]
  have hw : (⨅ i, V i : Subobject M).arrow ≫ quotientDiagonal U ≫
      quotientProductProjection h = 0 := by
    rw [← he, kernelSubobject_arrow_comp]
  have ht : IsLimit (KernelFork.ofι (⨅ i, V i : Subobject M).arrow hw) := by
    refine KernelFork.IsLimit.ofι' _ _ fun x hx ↦ ⟨factorThru _ x ?_, factorThru_arrow _ _ _⟩
    rw [← he, kernelSubobject_factors_iff]
    exact hx
  exact IsPullback.of_bot (by simpa using IsPullback.of_isLimit_kernelFork ht)
    (intervalRestriction_comp h).symm (IsPullback.of_isLimit_kernelFork (intervalProductIsKernel h))

/-- The square is also a pushout precisely when the larger cut is epic. -/
theorem isPushout_quotientDiagonal_iff [Epi (quotientProductProjection h)] :
    IsPushout (⨅ i, V i : Subobject M).arrow (intervalRestriction h) (quotientDiagonal U)
      (j) ↔ Epi (quotientDiagonal V) := by
  rw [(isPullback_quotientDiagonal h).isPushout_iff_epi_of_kernel _ _
    (intervalProductIsKernel h), quotientDiagonal_projection]

end CategoryTheory.Subobject
