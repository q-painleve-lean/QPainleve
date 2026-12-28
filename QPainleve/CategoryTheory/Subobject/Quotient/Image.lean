/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Subobject.Image

/-! # The image of an intermediate subobject in a quotient -/

public noncomputable section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {U V : Subobject M} (h : U ≤ V)

local notation "p" => cokernel.π (Subobject.arrow U)
local notation "a" => Subobject.arrow V ≫ p

private abbrev quotientMap :=
  cokernel.desc (ofLE U V h) (a) (by rw [← Category.assoc, ofLE_arrow, cokernel.condition])

private theorem mono_quotientMap : Mono (quotientMap h) := by
  have hm := (cokernelCompSequence_shortExact (ofLE U V h) V.arrow).mono_f
  let i := cokernelIsoOfEq (ofLE_arrow h)
  have he : quotientMap h = (cokernelCompSequence (ofLE U V h) V.arrow).f ≫ i.hom := by
    apply (cancel_epi (cokernel.π (ofLE U V h))).mp
    simp [quotientMap, i]
  rw [he]
  infer_instance

/-- The quotient V/U is the image of V in M/U. -/
def cokernelOfLEImageIso :
    cokernel (ofLE U V h) ≅ (imageSubobject (V.arrow ≫ cokernel.π U.arrow) : C) := by
  have := mono_quotientMap h
  refine isoOfMkEq (quotientMap h) _ ?_
  rw [← imageSubobject_mono (quotientMap h),
    ← imageSubobject_comp_eq_of_epi (cokernel.π (ofLE U V h)), quotientMap, cokernel.π_desc]

@[reassoc (attr := simp)]
theorem cokernelOfLEImageIso_hom_arrow :
    (cokernelOfLEImageIso h).hom ≫ (imageSubobject (a)).arrow =
      cokernel.desc (ofLE U V h) (a)
        (by rw [← Category.assoc, ofLE_arrow, cokernel.condition]) := by
  simp only [cokernelOfLEImageIso, isoOfMkEq_hom, ofMkLE_arrow]

@[reassoc (attr := simp)]
theorem π_cokernelOfLEImageIso_hom :
    cokernel.π (ofLE U V h) ≫ (cokernelOfLEImageIso h).hom =
      factorThruImageSubobject (V.arrow ≫ cokernel.π U.arrow) := by
  apply (cancel_mono (imageSubobject (a)).arrow).mp
  rw [Category.assoc, cokernelOfLEImageIso_hom_arrow, cokernel.π_desc, imageSubobject_arrow_comp]

@[reassoc (attr := simp)]
theorem factorThruImageSubobject_cokernelOfLEImageIso_inv :
    factorThruImageSubobject (a) ≫ (cokernelOfLEImageIso h).inv = cokernel.π (ofLE U V h) := by
  rw [← π_cokernelOfLEImageIso_hom h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Subobject
