/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Exact
public import TauCeti.CategoryTheory.Subobject.Limits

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

section Single

variable (U : Subobject M) [HasCokernel U.arrow] [PreservesColimit (parallelPair U.arrow 0) F]
    [HasImage (F.map U.arrow)] [Epi (factorThruImage (F.map U.arrow))]
    [HasCokernel (F.map U.arrow)] [HasCokernel (image.ι (F.map U.arrow))]
    [HasCokernel (imageSubobject (F.map U.arrow)).arrow]

/-- Applying the functor to a quotient gives the quotient by the image of the
mapped subobject inclusion. -/
def mapCokernelArrowIso :
    F.obj (cokernel U.arrow) ≅ cokernel (imageSubobject (F.map U.arrow)).arrow :=
  PreservesCokernel.iso F U.arrow ≪≫ (cokernelImageι (F.map U.arrow)).symm ≪≫
    cokernel.mapIso _ _ (imageSubobjectIso (F.map U.arrow)).symm (Iso.refl _)
      (by rw [Iso.refl_hom, Category.comp_id, Iso.symm_hom, imageSubobject_arrow'])

@[reassoc (attr := simp)]
theorem map_π_mapCokernelArrowIso_hom :
    F.map (cokernel.π U.arrow) ≫ (F.mapCokernelArrowIso U).hom =
      cokernel.π (imageSubobject (F.map U.arrow)).arrow := by
  simp [mapCokernelArrowIso, cokernel.mapIso]

end Single

end Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] {M : C}

section

variable {X Y Z : C}

/-- Postcomposition preserves the kernel of an epimorphism precisely
when the second morphism is monic. -/
theorem Limits.kernelSubobject_comp_eq_iff_of_epi (p : X ⟶ Y) [Epi p] (i : Y ⟶ Z) :
    kernelSubobject (p ≫ i) = kernelSubobject p ↔ Mono i := by
  refine ⟨fun h ↦ Preadditive.mono_of_cancel_zero _ ?_, fun _ ↦ kernelSubobject_comp_mono _ _⟩
  intro T a ha
  have hh : pullback.fst a p ≫ a = 0 := by
    rw [pullback.condition, ← kernelSubobject_factors_iff, ← h, kernelSubobject_factors_iff,
      ← Category.assoc, ← pullback.condition, Category.assoc, ha, comp_zero]
  exact zero_of_epi_comp _ hh

/-- Preserving just the cokernel of the kernel inclusion suffices to
preserve an epimorphism and exactness at its source. -/
theorem Functor.imageSubobject_map_kernelSubobject_and_epi_map_of_epi (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (f : X ⟶ Y) [Epi f]
    [PreservesColimit (parallelPair (kernelSubobject f).arrow 0) F] :
    imageSubobject (F.map (kernelSubobject f).arrow) = kernelSubobject (F.map f) ∧
      Epi (F.map f) := by
  let S := ShortComplex.mk (kernelSubobject f).arrow f (kernelSubobject_arrow_comp f)
  have he : S.Exact := by
    rw [ShortComplex.exact_iff_image_eq_kernel]
    change imageSubobject (kernelSubobject f).arrow = kernelSubobject f
    rw [imageSubobject_mono, Subobject.mk_arrow]
  have : Epi S.g := show Epi f by infer_instance
  have : PreservesColimit (parallelPair S.f 0) F :=
    show PreservesColimit (parallelPair (kernelSubobject f).arrow 0) F by infer_instance
  have hm := CokernelCofork.mapIsColimit _ he.gIsCokernel F
  exact ⟨((S.map F).exact_iff_image_eq_kernel).mp ((S.map F).exact_of_g_is_cokernel hm),
    epi_of_isColimit_cofork hm⟩

/-- Factoring a map through its image leaves its kernel subobject unchanged. -/
theorem Limits.kernelSubobject_abelian_factorThruImage (a : X ⟶ Y) :
    kernelSubobject (Abelian.factorThruImage a) = kernelSubobject a := by
  simpa only [Abelian.image.fac] using
    (kernelSubobject_comp_mono (Abelian.factorThruImage a) (Abelian.image.ι a)).symm

/-- A right exact functor carries the kernel onto the new kernel
precisely when it keeps the image inclusion monic. -/
theorem Functor.imageSubobject_map_kernelSubobject_eq_iff (F : C ⥤ D)
    [F.PreservesZeroMorphisms] (a : X ⟶ Y)
    [PreservesColimit (parallelPair (kernelSubobject a).arrow 0) F] :
    imageSubobject (F.map (kernelSubobject a).arrow) = kernelSubobject (F.map a) ↔
      Mono (F.map (Abelian.image.ι a)) := by
  have hc : PreservesColimit
      (parallelPair (kernelSubobject (Abelian.factorThruImage a)).arrow 0) F := by
    rw [kernelSubobject_abelian_factorThruImage]
    infer_instance
  obtain ⟨he, hepi⟩ :=
    F.imageSubobject_map_kernelSubobject_and_epi_map_of_epi (Abelian.factorThruImage a)
  rw [kernelSubobject_abelian_factorThruImage] at he
  rw [he, eq_comm,
    ← kernelSubobject_comp_eq_iff_of_epi (F.map (Abelian.factorThruImage a)),
    ← F.map_comp, Abelian.image.fac]

end

namespace Functor

variable (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Right exactness at the kernel of an epimorphism, as an equality of subobjects. -/
theorem imageSubobject_map_kernelSubobject_of_epi {N : C} (f : M ⟶ N) [Epi f]
    [PreservesColimit (parallelPair (kernelSubobject f).arrow 0) F] :
    imageSubobject (F.map (kernelSubobject f).arrow) = kernelSubobject (F.map f) :=
  (F.imageSubobject_map_kernelSubobject_and_epi_map_of_epi f).1

end Functor

namespace Subobject

variable {S T : Subobject M} (h : S ≤ T)

/-- Projection from the quotient by the smaller subobject onto the quotient by the larger. -/
def quotientProjection : cokernel S.arrow ⟶ cokernel T.arrow :=
  cokernel.map _ _ (ofLE S T h) (𝟙 M) (by simp)

@[reassoc (attr := simp)]
theorem π_quotientProjection :
    cokernel.π S.arrow ≫ quotientProjection h = cokernel.π T.arrow := by
  simp [quotientProjection]

instance : Epi (quotientProjection h) :=
  epi_of_epi_fac (π_quotientProjection h)

@[simp] theorem quotientProjection_refl (S : Subobject M) :
    quotientProjection (le_refl S) = 𝟙 _ := by
  rw [← cancel_epi (cokernel.π S.arrow)]
  simp

@[reassoc (attr := simp)]
theorem quotientProjection_comp {U : Subobject M} (h' : T ≤ U) :
    quotientProjection h ≫ quotientProjection h' = quotientProjection (h.trans h') := by
  rw [← cancel_epi (cokernel.π S.arrow)]
  simp

end Subobject

end CategoryTheory
