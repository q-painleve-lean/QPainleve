/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Interval
import QPainleve.CategoryTheory.Subobject.Diagonal.Exact
import QPainleve.CategoryTheory.Abelian.KernelCokernelComp
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subobject.Pullback

/-! # Computing kernels and cokernels on intervals

Given U ≤ V, restrict the simultaneous quotient map for U to the intersection
of V. Its target shrinks to the product of the interval subquotients Vᵢ/Uᵢ.
It always computes the kernel. It computes the cokernel as soon as the
simultaneous quotient map for V is epic.
-/

public noncomputable section

open CategoryTheory.Limits TauCeti

universe w

namespace CategoryTheory.Subobject

section

variable {C : Type*} [Category* C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] {M : C} {I : Type*} {U V : I → Subobject M}

/-- Each component contains the intersection, without assuming coproducts. -/
theorem iInf_le_step (i : I) : (⨅ j, V j) ≤ V i :=
  (isGLB_sInf (Set.range V)).1 (Set.mem_range_self i)

/-- Componentwise inclusion induces inclusion on intersections. -/
theorem iInf_le_iInf (h : U ≤ V) : (⨅ i, U i) ≤ ⨅ i, V i := by
  apply (isGLB_sInf (Set.range V)).2
  rintro _ ⟨i, rfl⟩
  exact (iInf_le_step (V := U) i).trans (h i)

end

variable {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] {M : C}
    {I : Type*} [HasProductsOfShape I C] {U V : I → Subobject M} (h : U ≤ V)

local notation "A" => quotientDiagonal U
local notation "B" => quotientProductProjection h
local notation "L" => (⨅ i, V i : Subobject M)
local notation "D" => (⨅ i, U i : Subobject M)

private theorem eq_ker_comp : L = kernelSubobject (A ≫ B) := by
  rw [quotientDiagonal_projection, kernelSubobject_quotientDiagonal]

/-- Restricting the diagonal to an intersection, with the smaller interval target. -/
def intervalRestriction : (L : C) ⟶ ∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i)) :=
  Pi.lift fun i ↦ ofLE _ _ (iInf_le_step (V := V) i) ≫ cokernel.π (ofLE _ _ (h i))

@[reassoc (attr := simp)]
theorem intervalRestriction_π (i : I) :
    intervalRestriction h ≫ Pi.π _ i =
      ofLE _ _ (iInf_le_step (V := V) i) ≫ cokernel.π (ofLE _ _ (h i)) :=
  Pi.lift_comp_π _ _

/-- After inclusion in the product of quotients this is the original diagonal. -/
@[reassoc (attr := simp)]
theorem intervalRestriction_comp :
    intervalRestriction h ≫ (intervalProductIso h).hom ≫ kernel.ι (B) = (L).arrow ≫ A := by
  ext i
  simp

/-- No surjectivity is required to compute the kernel of the restriction. -/
@[simp] theorem kernelSubobject_intervalRestriction :
    kernelSubobject (intervalRestriction h) = (pullback (L).arrow).obj D := by
  rw [← kernelSubobject_quotientDiagonal U, pullback_kernelSubobject, ← intervalRestriction_comp,
    kernelSubobject_comp_mono]

/-- Identify the original intersection as the kernel inside the larger one. -/
def intervalRestrictionKernelIso : (D : C) ≅ kernel (intervalRestriction h) :=
  IsLimit.conePointUniqueUpToIso
    (isLimitKernelForkOfLE (iInf_le_iInf h) _ (kernelSubobject_intervalRestriction h))
    (limit.isLimit (parallelPair (intervalRestriction h) 0))

@[reassoc (attr := simp)]
theorem intervalRestrictionKernelIso_hom_ι :
    (intervalRestrictionKernelIso h).hom ≫ kernel.ι _ = ofLE D L (iInf_le_iInf h) :=
  IsLimit.conePointUniqueUpToIso_hom_comp
    (isLimitKernelForkOfLE (iInf_le_iInf h) _ (kernelSubobject_intervalRestriction h))
    (limit.isLimit (parallelPair (intervalRestriction h) 0)) WalkingParallelPair.zero

section Cokernel

/-- Identify the larger intersection with the kernel of the composite
of the smaller diagonal and the projection to the larger quotients. -/
def intersectionIso : (L : C) ≅ kernel (A ≫ B) :=
  isoOfEq _ _ (eq_ker_comp h) ≪≫ kernelSubobjectIso _

@[reassoc (attr := simp)]
theorem intersectionIso_hom_ι :
    (intersectionIso h).hom ≫ kernel.ι _ = (L).arrow := by
  simp [intersectionIso]

private theorem comm :
    intervalRestriction h ≫ (intervalProductIso h).hom =
      (intersectionIso h).hom ≫ kernel.map (A ≫ B) B A (𝟙 _) (by simp) := by
  rw [← cancel_mono (kernel.ι (B)), Category.assoc, intervalRestriction_comp]
  simp

variable [Epi (quotientDiagonal V)]

/-- Surjectivity at V identifies the obstruction at U with the cokernel on intervals. -/
def intervalRestrictionCokernelIso :
    cokernel (intervalRestriction h) ≅ cokernel (quotientDiagonal U) :=
  letI : Epi (A ≫ B) := by rw [quotientDiagonal_projection]; infer_instance
  cokernel.mapIso _ _ (intersectionIso h) (intervalProductIso h) (comm h) ≪≫
    cokernelKernelMapIso A B

@[reassoc (attr := simp)]
theorem π_intervalRestrictionCokernelIso_hom :
    cokernel.π (intervalRestriction h) ≫ (intervalRestrictionCokernelIso h).hom =
      (intervalProductIso h).hom ≫ kernel.ι (B) ≫ cokernel.π (A) := by
  simp [intervalRestrictionCokernelIso, cokernel.mapIso]

end Cokernel

section Surjective

variable [Epi (quotientDiagonal U)]

/-- The quotient of intersections is canonically the product of the interval
subquotients. Only surjectivity at U is needed. -/
def quotientIntersectionIso :
    cokernel (ofLE D L (iInf_le_iInf h)) ≅ ∏ᶜ fun i ↦ cokernel (ofLE _ _ (h i)) :=
  cokernelOfLEKernelSubobjectIso A B (kernelSubobject_quotientDiagonal U).symm
    (eq_ker_comp h) (iInf_le_iInf h) ≪≫ (intervalProductIso h).symm

@[reassoc (attr := simp)]
theorem π_quotientIntersectionIso_hom :
    cokernel.π (ofLE D L (iInf_le_iInf h)) ≫ (quotientIntersectionIso h).hom =
      intervalRestriction h := by
  rw [← cancel_mono ((intervalProductIso h).hom ≫ kernel.ι (B)), intervalRestriction_comp]
  simp [quotientIntersectionIso]

instance : Epi (intervalRestriction h) := by
  rw [← π_quotientIntersectionIso_hom]
  infer_instance

end Surjective

end CategoryTheory.Subobject
