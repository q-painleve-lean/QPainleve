/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.ProductMap
public import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction

/-! # Naturality of the diagonal computation on intervals -/

public noncomputable section

open CategoryTheory.Limits

universe w

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] [LocallySmall.{w} C] [WellPowered.{w} C]
    [HasWidePullbacks.{w} C] [HasCoproducts.{w} C] {M : C}

variable {I : Type*} [HasProductsOfShape I C]
    {U V U' V' U'' V'' : I → Subobject M}
    (h : U ≤ V) (h' : U' ≤ V') (u : U ≤ U') (v : V ≤ V')

@[reassoc]
theorem intervalRestriction_naturality :
    ofLE _ _ (iInf_mono v) ≫ intervalRestriction h' =
      intervalRestriction h ≫ intervalProductMap h h' u v := by
  ext i
  simp

/-- On kernels this comparison is the inclusion of intersections. -/
@[reassoc (attr := simp)]
theorem intervalRestrictionKernelIso_hom_map :
    (intervalRestrictionKernelIso h).hom ≫
        kernel.map _ _ _ _ (intervalRestriction_naturality h h' u v).symm =
      ofLE _ _ (iInf_mono u) ≫ (intervalRestrictionKernelIso h').hom := by
  rw [← cancel_mono (kernel.ι _)]
  simp

/-- On cokernels it is induced by projecting the simultaneous quotients. -/
@[reassoc (attr := simp)]
theorem cokernelMap_intervalRestriction_comp [Epi (quotientDiagonal V)]
    [Epi (quotientDiagonal V')] :
    cokernel.map _ _ _ _ (intervalRestriction_naturality h h' u v) ≫
        (intervalRestrictionCokernelIso h').hom =
      (intervalRestrictionCokernelIso h).hom ≫
        cokernel.map (quotientDiagonal U) (quotientDiagonal U') (𝟙 M)
          (quotientProductProjection u) (by simp) := by
  rw [← cancel_epi (cokernel.π (intervalRestriction h))]
  simp

/-- The canonical identification of the interval quotient
respects simultaneous changes of both endpoints. -/
@[reassoc (attr := simp)]
theorem intervalMap_comp_quotientIntersectionIso_hom [Epi (quotientDiagonal U)]
    [Epi (quotientDiagonal U')] :
    intervalMap (iInf_mono h) (iInf_mono h') (iInf_mono u) (iInf_mono v) ≫
        (quotientIntersectionIso h').hom =
      (quotientIntersectionIso h).hom ≫ intervalProductMap h h' u v := by
  rw [← cancel_epi (cokernel.π (ofLE _ _ (iInf_mono h)))]
  simp [intervalRestriction_naturality h h' u v]

end CategoryTheory.Subobject
