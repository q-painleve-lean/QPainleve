/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic

/-! # Intersections under a right exact functor

A right exact functor need not preserve kernels. If the simultaneous quotient map
is epic, the image of the mapped kernel inclusion is nevertheless the full intersection
of the images. Monicity of that inclusion is a separate issue.
-/

public noncomputable section

open CategoryTheory.Limits

universe w w'

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*}

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C] [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]
    [HasCoproducts.{w'} D]

/-- The subobject kernel of a simultaneous quotient is the intersection. -/
@[simp] theorem Subobject.kernelSubobject_quotientDiagonal (U : I → Subobject M)
    [HasProduct fun i ↦ cokernel (U i).arrow] :
    kernelSubobject (quotientDiagonal U) = ⨅ i, U i := by
  rw [quotientDiagonal_def]
  exact (isGLB_kernelSubobject_piLift_of_isNormalMonoCategory U).unique isGLB_iInf

namespace Functor

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [HasProductsOfShape I D]
    (U : I → Subobject M) [HasProduct fun i ↦ cokernel (U i).arrow]
    [∀ i, PreservesColimit (parallelPair (U i).arrow 0) F]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (U i).arrow) F]

/-- The images commute with intersection exactly when the inclusion
of the image of the simultaneous quotient map stays monic. -/
theorem imageSubobject_map_iInf_arrow_eq_iff
    [PreservesColimit (parallelPair (⨅ i, U i).arrow 0) F] :
    imageSubobject (F.map (⨅ i, U i).arrow) =
      (⨅ i, imageSubobject (F.map (U i).arrow)) ↔
      Mono (F.map (Abelian.image.ι (Subobject.quotientDiagonal U))) := by
  have hc : PreservesColimit
      (parallelPair (kernelSubobject (Subobject.quotientDiagonal U)).arrow 0) F := by
    rw [Subobject.kernelSubobject_quotientDiagonal]
    infer_instance
  rw [← Subobject.kernelSubobject_quotientDiagonal, ← Subobject.kernelSubobject_quotientDiagonal,
    ← F.map_quotientDiagonal U, kernelSubobject_comp_mono,
    F.imageSubobject_map_kernelSubobject_eq_iff]

/-- An epic diagonal suffices to compute the new intersection by images,
as long as the functor preserves the indicated cokernels and product. -/
theorem imageSubobject_map_iInf_arrow_of_epi [Epi (Subobject.quotientDiagonal U)]
    [PreservesColimit (parallelPair (⨅ i, U i).arrow 0) F] :
    imageSubobject (F.map (⨅ i, U i).arrow) =
      ⨅ i, imageSubobject (F.map (U i).arrow) := by
  rw [F.imageSubobject_map_iInf_arrow_eq_iff]
  infer_instance

end Functor

end CategoryTheory
