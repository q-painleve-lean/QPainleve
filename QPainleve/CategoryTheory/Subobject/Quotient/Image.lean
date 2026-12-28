/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Quotient.Interval

/-! # The image of an intermediate subobject in a quotient -/

public noncomputable section

open CategoryTheory.Limits

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {U V : Subobject M} (h : U ≤ V)

local notation "p" => cokernel.π (Subobject.arrow U)
local notation "a" => Subobject.arrow V ≫ p

/-- The quotient V/U is the image of V in M/U. -/
def cokernelOfLEImageIso :
    cokernel (ofLE U V h) ≅ (imageSubobject (V.arrow ≫ cokernel.π U.arrow) : C) := by
  let m := (intervalKernelIso h).hom ≫ kernel.ι (quotientProjection h)
  exact isoOfMkEq m _ (Subobject.mk_eq_imageSubobject_of_mono (cokernel.π (ofLE U V h)) m
    (π_intervalKernelIso_hom_ι h))

@[reassoc (attr := simp)]
theorem cokernelOfLEImageIso_hom_arrow :
    (cokernelOfLEImageIso h).hom ≫ (imageSubobject (a)).arrow =
      cokernel.desc (ofLE U V h) (a)
        (by rw [← Category.assoc, ofLE_arrow, cokernel.condition]) := by
  apply (cancel_epi (cokernel.π (ofLE U V h))).mp
  simp only [cokernelOfLEImageIso, isoOfMkEq_hom, ofMkLE_arrow, π_intervalKernelIso_hom_ι,
    cokernel.π_desc]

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
