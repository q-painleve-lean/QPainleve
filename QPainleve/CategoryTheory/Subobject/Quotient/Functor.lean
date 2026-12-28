/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! # Mapping a quotient between subobjects -/

public noncomputable section

open CategoryTheory.Limits CategoryTheory.Subobject

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X : C} {U V : Subobject X} (h : U ≤ V)
    [Mono (F.map U.arrow)] [Mono (F.map V.arrow)]

include h in
/-- Order is preserved as soon as both inclusions stay monic. -/
theorem subobjectMk_map_arrow_le :
    Subobject.mk (F.map U.arrow) ≤ Subobject.mk (F.map V.arrow) :=
  mk_le_mk_of_comm (F.map (ofLE U V h)) (by rw [← F.map_comp, ofLE_arrow])

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]
    [HasCokernel (ofLE U V h)] [PreservesColimit (parallelPair (ofLE U V h) 0) F]
    [HasCokernel (ofLE _ _ (F.subobjectMk_map_arrow_le h))]

/-- A functor preserving the two inclusions and the interval cokernel
identifies the image of the interval quotient with the quotient of
the corresponding subobjects. -/
def mapCokernelOfLEIso :
    F.obj (cokernel (ofLE U V h)) ≅ cokernel (ofLE _ _ (F.subobjectMk_map_arrow_le h)) :=
  PreservesCokernel.iso F _ ≪≫ cokernel.mapIso _ _
    (underlyingIso (F.map U.arrow)).symm (underlyingIso (F.map V.arrow)).symm (by
      apply (cancel_mono (Subobject.mk (F.map V.arrow)).arrow).mp
      rw [Category.assoc, Iso.symm_hom, underlyingIso_arrow, ← F.map_comp, ofLE_arrow,
        Category.assoc, ofLE_arrow, Iso.symm_hom, underlyingIso_arrow])

@[reassoc (attr := simp)] theorem map_π_mapCokernelOfLEIso_hom :
    F.map (cokernel.π (ofLE U V h)) ≫ (F.mapCokernelOfLEIso h).hom =
      (underlyingIso (F.map V.arrow)).inv ≫
        cokernel.π (ofLE _ _ (F.subobjectMk_map_arrow_le h)) := by
  rw [mapCokernelOfLEIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    cokernel.mapIso_hom, cokernel.π_desc, Iso.symm_hom]

end CategoryTheory.Functor
