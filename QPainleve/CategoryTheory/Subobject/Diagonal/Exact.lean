/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import QPainleve.CategoryTheory.Subobject.Diagonal.Basic

/-! # Intersections as kernels and their images under a right exact functor

A right exact functor need not preserve kernels. If the simultaneous quotient map
is epic, the image of the mapped kernel inclusion is nevertheless the full intersection
of the images. Monicity of that inclusion is a separate issue.
-/

public noncomputable section

open CategoryTheory.Limits

universe w w'

namespace CategoryTheory

section

variable {C : Type*} [Category* C] [HasZeroMorphisms C] {M : C} {I : Type*}

/-- Any greatest lower bound of a family of normal subobjects computes the
kernel. Neither an ambient lattice nor kernels of other arrows are needed. -/
theorem Subobject.kernelSubobject_quotientDiagonal_of_isGLB (U : I → Subobject M)
    [∀ i, NormalMono (U i).arrow] [∀ i, HasCokernel (U i).arrow]
    [HasProduct fun i ↦ cokernel (U i).arrow] [hk : HasKernel (quotientDiagonal U)]
    {T : Subobject M} (h : IsGLB (Set.range U) T) :
    kernelSubobject (quotientDiagonal U) = T := by
  revert hk
  rw [quotientDiagonal_def]
  intro hk
  exact (isGLB_kernelSubobject_piLift U).unique h

/-- In a normal-mono category the subobject kernel is the intersection. -/
@[simp] theorem Subobject.kernelSubobject_quotientDiagonal
    [IsNormalMonoCategory C] [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    (U : I → Subobject M) [∀ i, HasCokernel (U i).arrow]
    [HasProduct fun i ↦ cokernel (U i).arrow] [HasKernel (quotientDiagonal U)] :
    kernelSubobject (quotientDiagonal U) = ⨅ i, U i := by
  let := fun i ↦ normalMonoOfMono (U i).arrow
  exact kernelSubobject_quotientDiagonal_of_isGLB U (isGLB_sInf (Set.range U))

end

section

open Subobject

variable {C : Type*} [Category* C] [HasZeroMorphisms C] [IsNormalMonoCategory C]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    {M A : C} {I : Type*} {S : I → Subobject M} [∀ i, HasCokernel (S i).arrow]
    [HasProduct fun i ↦ cokernel (S i).arrow]
    {a : A ⟶ M} {z : a ≫ quotientDiagonal S = 0}

namespace Limits.IsLimit

/-- A limiting fork for the diagonal exhibits the intersection as its first arrow. -/
theorem iInf_eq_mk_of_quotientDiagonal (h : IsLimit (KernelFork.ofι a z)) :
    have : Mono a := mono_of_isLimit_fork h
    (⨅ i, S i) = Subobject.mk a := by
  have : Mono a := mono_of_isLimit_fork h
  let : HasKernel (quotientDiagonal S) := ⟨⟨_, h⟩⟩
  rw [← kernelSubobject_quotientDiagonal]
  exact Subobject.mk_eq_mk_of_comm _ _ ((kernelIsKernel _).conePointUniqueUpToIso h)
    (IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero)

/-- The vertex of any limiting fork for the diagonal is the intersection. -/
def iInfIsoOfQuotientDiagonal (h : IsLimit (KernelFork.ofι a z)) :
    A ≅ Subobject.underlying.obj (⨅ i, S i) :=
  have : Mono a := mono_of_isLimit_fork h
  Subobject.isoOfMkEq _ _ h.iInf_eq_mk_of_quotientDiagonal.symm

@[reassoc (attr := simp)]
theorem iInfIsoOfQuotientDiagonal_hom_arrow (h : IsLimit (KernelFork.ofι a z)) :
    h.iInfIsoOfQuotientDiagonal.hom ≫ (⨅ i, S i).arrow = a := by
  have : Mono a := mono_of_isLimit_fork h
  exact Subobject.ofMkLE_arrow h.iInf_eq_mk_of_quotientDiagonal.ge

end Limits.IsLimit

end

section

open Subobject

variable {C : Type*} [Category* C] [Preadditive C] [IsNormalMonoCategory C]
    [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    {M A : C} {I : Type*} {S : I → Subobject M} [∀ i, HasCokernel (S i).arrow]
    [HasProduct fun i ↦ cokernel (S i).arrow]
    {a : A ⟶ M} {z : a ≫ quotientDiagonal S = 0}

namespace ShortComplex.Exact

variable [Balanced C] [Mono a]

/-- An exact pair ending in the simultaneous quotient presents the
intersection when its first arrow is monic. -/
theorem iInf_eq_mk_of_exact_quotientDiagonal
    (h : (ShortComplex.mk a (quotientDiagonal S) z).Exact) :
    (⨅ i, S i) = Subobject.mk a :=
  h.fIsKernel.iInf_eq_mk_of_quotientDiagonal

/-- A monic first arrow in an exact pair ending in the simultaneous quotient
identifies its source with the intersection. -/
def iInfIsoOfExactQuotientDiagonal
    (h : (ShortComplex.mk a (quotientDiagonal S) z).Exact) :
    A ≅ Subobject.underlying.obj (⨅ i, S i) :=
  h.fIsKernel.iInfIsoOfQuotientDiagonal

@[reassoc (attr := simp)]
theorem iInfIsoOfExactQuotientDiagonal_hom_arrow
    (h : (ShortComplex.mk a (quotientDiagonal S) z).Exact) :
    (iInfIsoOfExactQuotientDiagonal h).hom ≫ (⨅ i, S i).arrow = a := by
  simp [iInfIsoOfExactQuotientDiagonal]

end ShortComplex.Exact

end

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    {M : C} {I : Type*}

variable [LocallySmall.{w} C] [WellPowered.{w} C] [HasWidePullbacks.{w} C]
    [LocallySmall.{w'} D] [WellPowered.{w'} D] [HasWidePullbacks.{w'} D]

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
