/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Limits

/-!
# Functorial comparison of kernels and quotients
-/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory

/-- A morphism vanishes after postcomposition if its image lies in a subobject
on which the postcomposing morphism vanishes. -/
theorem Limits.comp_eq_zero_of_imageSubobject_le {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X Y Z : C} {a : X ⟶ Y} [HasImage a] {S : Subobject Y} {g : Y ⟶ Z}
    (h : imageSubobject a ≤ S) (hz : S.arrow ≫ g = 0) : a ≫ g = 0 := by
  have hk := S.factorThru_arrow a ((imageSubobject_le_iff_factors _ _).mp h)
  rw [← hk, Category.assoc, hz, comp_zero]

namespace Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroMorphisms E]
    {M : C} {N : D} (F : C ⥤ E) [F.PreservesZeroMorphisms]

/-- A map of ambient objects taking one image into the other induces a map of
quotients. Only the functor on the source has to preserve the cokernel. -/
theorem exists_map_cokernel_of_image_le
    (G : D ⥤ E) [G.PreservesZeroMorphisms] (U : Subobject M) (V : Subobject N)
    [HasCokernel U.arrow] [HasCokernel V.arrow] [PreservesColimit (parallelPair U.arrow 0) F]
    (f : F.obj M ⟶ G.obj N) [HasCokernel (F.map U.arrow)]
    [HasImage (F.map U.arrow ≫ f)] [HasImage (G.map V.arrow)]
    [Epi (factorThruImageSubobject (G.map V.arrow))]
    (h : imageSubobject (F.map U.arrow ≫ f) ≤ imageSubobject (G.map V.arrow)) :
    ∃ t, F.map (cokernel.π U.arrow) ≫ t = f ≫ G.map (cokernel.π V.arrow) := by
  have hz : (imageSubobject (G.map V.arrow)).arrow ≫ G.map (cokernel.π V.arrow) = 0 :=
    imageSubobject_arrow_comp_eq_zero (by rw [← Functor.map_comp, cokernel.condition,
      Functor.map_zero])
  have hw : F.map U.arrow ≫ f ≫ G.map (cokernel.π V.arrow) = 0 := by
    rw [← Category.assoc]
    exact comp_eq_zero_of_imageSubobject_le h hz
  refine ⟨(PreservesCokernel.iso F U.arrow).hom ≫ cokernel.desc _ _ hw, ?_⟩
  rw [PreservesCokernel.π_iso_hom_assoc, cokernel.π_desc]

/-- A functor preserving the kernel of `g` maps its subobject inclusion to a mono. -/
theorem mono_map_kernelSubobject_arrow {L : C} (g : M ⟶ L) [HasKernel g] [HasKernel (F.map g)]
    [PreservesLimit (parallelPair g 0) F] : Mono (F.map (kernelSubobject g).arrow) := by
  rw [← kernelSubobject_arrow, Functor.map_comp, ← kernelComparison_comp_ι]
  infer_instance

/-- Preserving a kernel gives equality with the new kernel as a subobject. -/
@[simp] theorem mk_map_kernelSubobject {L : C} (g : M ⟶ L) [HasKernel g] [HasKernel (F.map g)]
    [PreservesLimit (parallelPair g 0) F] :
    letI := F.mono_map_kernelSubobject_arrow g
    Subobject.mk (F.map (kernelSubobject g).arrow) = kernelSubobject (F.map g) := by
  let := F.mono_map_kernelSubobject_arrow g
  symm
  exact Subobject.mk_eq_mk_of_comm _ _ ((PreservesKernel.iso F g).symm ≪≫
    F.mapIso (kernelSubobjectIso g).symm) (by
      rw [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Iso.symm_hom, Category.assoc,
        ← Functor.map_comp, kernelSubobject_arrow', PreservesKernel.iso_inv_ι])

end Functor

end CategoryTheory
