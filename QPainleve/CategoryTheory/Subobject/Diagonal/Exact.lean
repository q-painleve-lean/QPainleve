/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic
public import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Subobject.Limits

/-! # Intersections for an epimorphic quotient diagonal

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

namespace Functor

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Right exactness at the kernel of an epimorphism, as an equality of subobjects. -/
theorem imageSubobject_map_kernelSubobject_of_epi {N : C} (f : M ⟶ N) [Epi f]
    [PreservesColimit (parallelPair (kernelSubobject f).arrow 0) F] :
    imageSubobject (F.map (kernelSubobject f).arrow) = kernelSubobject (F.map f) := by
  let S := ShortComplex.mk (kernelSubobject f).arrow f (kernelSubobject_arrow_comp f)
  have he : S.Exact := by
    rw [ShortComplex.exact_iff_image_eq_kernel]
    change imageSubobject (kernelSubobject f).arrow = kernelSubobject f
    rw [imageSubobject_mono, Subobject.mk_arrow]
  exact ((S.map F).exact_iff_image_eq_kernel).mp
    (he.map_of_epi_of_preservesCokernel F (show Epi f by infer_instance)
      (show PreservesColimit (parallelPair (kernelSubobject f).arrow 0) F by infer_instance))

end Functor

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [HasCoproducts.{w} C] [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]
    [HasCoproducts.{w'} D]

/-- The subobject kernel of a simultaneous quotient is the intersection. -/
theorem Subobject.kernelSubobject_quotientDiagonal (U : I → Subobject M)
    [HasProduct fun i ↦ cokernel (U i).arrow] :
    kernelSubobject (quotientDiagonal U) = ⨅ i, U i := by
  rw [quotientDiagonal_def]
  exact (isGLB_kernelSubobject_piLift_of_isNormalMonoCategory U).unique isGLB_iInf

namespace Functor

variable (F : C ⥤ D) [F.PreservesZeroMorphisms] [HasProductsOfShape I D]
    (U : I → Subobject M) [HasProduct fun i ↦ cokernel (U i).arrow]
    [∀ i, PreservesColimit (parallelPair (U i).arrow 0) F]
    [PreservesLimit (Discrete.functor fun i ↦ cokernel (U i).arrow) F]

/-- An epic diagonal suffices to compute the new intersection by images,
as long as the functor preserves the indicated cokernels and product. -/
theorem imageSubobject_map_iInf_arrow_of_epi [Epi (Subobject.quotientDiagonal U)]
    [PreservesColimit (parallelPair (⨅ i, U i).arrow 0) F] :
    imageSubobject (F.map (⨅ i, U i).arrow) =
      ⨅ i, imageSubobject (F.map (U i).arrow) := by
  have hc : PreservesColimit
      (parallelPair (kernelSubobject (Subobject.quotientDiagonal U)).arrow 0) F := by
    rw [Subobject.kernelSubobject_quotientDiagonal]
    infer_instance
  rw [← Subobject.kernelSubobject_quotientDiagonal, imageSubobject_map_kernelSubobject_of_epi,
    ← Subobject.kernelSubobject_quotientDiagonal, ← F.map_quotientDiagonal U,
    kernelSubobject_comp_mono]

end Functor

end CategoryTheory
