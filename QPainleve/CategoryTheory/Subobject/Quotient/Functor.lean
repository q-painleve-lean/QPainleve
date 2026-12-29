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

include h in
/-- Order is preserved as soon as both inclusions stay monic. -/
theorem subobjectMk_map_arrow_le [Mono (F.map U.arrow)] [Mono (F.map V.arrow)] :
    Subobject.mk (F.map U.arrow) ≤ Subobject.mk (F.map V.arrow) :=
  mk_le_mk_of_comm (F.map (ofLE U V h)) (by rw [← F.map_comp, ofLE_arrow])

/-- Mapping the canonical representative of a mono gives the same subobject as
mapping the original mono. -/
@[simp] theorem subobjectMk_map_arrow_mk {A : C} (m : A ⟶ X) [Mono m]
    [Mono (F.map m)] [Mono (F.map (Subobject.mk m).arrow)] :
    Subobject.mk (F.map (Subobject.mk m).arrow) = Subobject.mk (F.map m) := by
  apply Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso m))
  rw [Functor.mapIso_hom, ← F.map_comp, Subobject.underlyingIso_hom_comp_eq_mk]

variable {U' V' : Subobject (F.obj X)} (k : U' ≤ V')
    (e : F.obj (U : C) ⟶ U') [Epi e] (i : F.obj (V : C) ≅ V')
    (he : e ≫ U'.arrow = F.map U.arrow) (hi : i.hom ≫ V'.arrow = F.map V.arrow)
    [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]
    [HasCokernel (ofLE U V h)] [PreservesColimit (parallelPair (ofLE U V h) 0) F]
    [HasCokernel (ofLE U' V' k)]

include he hi

/-- A functor preserving the interval cokernel identifies it with
the new quotient if the lower comparison is epic and the upper
comparison is an isomorphism. -/
def mapCokernelOfLEIso :
    F.obj (cokernel (ofLE U V h)) ≅ cokernel (ofLE U' V' k) :=
  PreservesCokernel.iso F _ ≪≫ cokernel.mapIso _ (e ≫ ofLE _ _ k)
    (Iso.refl _) i (by
      apply (cancel_mono V'.arrow).mp
      rw [Category.assoc, hi, ← F.map_comp, ofLE_arrow, Iso.refl_hom, Category.id_comp,
        Category.assoc, ofLE_arrow, he]) ≪≫ cokernelEpiComp (ofLE _ _ k) e

@[reassoc (attr := simp)] theorem map_π_mapCokernelOfLEIso_hom :
    F.map (cokernel.π (ofLE U V h)) ≫ (F.mapCokernelOfLEIso h k e i he hi).hom =
      i.hom ≫ cokernel.π (ofLE U' V' k) := by
  rw [mapCokernelOfLEIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    Iso.trans_hom, cokernel.mapIso_hom, cokernel.π_desc_assoc, cokernelEpiComp_hom,
    Category.assoc, cokernel.π_desc]

end CategoryTheory.Functor
