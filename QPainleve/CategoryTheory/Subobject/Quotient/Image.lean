/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.SubquotientPresentation
import TauCeti.CategoryTheory.Subobject.Pullback
import TauCeti.CategoryTheory.Subobject.Limits

/-! # The image of an intermediate subobject in a quotient -/

public noncomputable section

open CategoryTheory.Limits TauCeti

namespace CategoryTheory.Subobject

variable {C : Type*} [Category* C] [Abelian C] {M : C}
    {U V : Subobject M} (h : U ≤ V)

local notation "p" => cokernel.π (Subobject.arrow U)
local notation "a" => Subobject.arrow V ≫ p

private theorem eq_pullback :
    kernelSubobject (factorThruImageSubobject (a)) = (pullback V.arrow).obj U := by
  rw [← kernelSubobject_comp_mono _ (imageSubobject (a)).arrow]
  simp only [imageSubobject_arrow_comp]
  conv_rhs =>
    rw [← mk_arrow U, ← kernelSubobject_cokernel_π_of_isNormalMonoCategory,
      pullback_kernelSubobject]

/-- The quotient V/U is the image of V in M/U. -/
def cokernelOfLEImageIso :
    cokernel (ofLE U V h) ≅ (imageSubobject (V.arrow ≫ cokernel.π U.arrow) : C) :=
  (SubquotientPresentation.ofEpi h (factorThruImageSubobject (a)) eq_pullback).iso

@[reassoc (attr := simp)]
theorem π_cokernelOfLEImageIso_hom :
    cokernel.π (ofLE U V h) ≫ (cokernelOfLEImageIso h).hom =
      factorThruImageSubobject (V.arrow ≫ cokernel.π U.arrow) :=
  (SubquotientPresentation.cokernel_π_iso_hom _).trans
    (SubquotientPresentation.π_ofEpi h _ eq_pullback)

@[reassoc (attr := simp)]
theorem cokernelOfLEImageIso_hom_arrow :
    (cokernelOfLEImageIso h).hom ≫ (imageSubobject (a)).arrow =
      cokernel.desc (ofLE U V h) (a)
        (by rw [← Category.assoc, ofLE_arrow, cokernel.condition]) := by
  apply (cancel_epi (cokernel.π (ofLE U V h))).mp
  rw [π_cokernelOfLEImageIso_hom_assoc, imageSubobject_arrow_comp, cokernel.π_desc]

@[reassoc (attr := simp)]
theorem factorThruImageSubobject_cokernelOfLEImageIso_inv :
    factorThruImageSubobject (a) ≫ (cokernelOfLEImageIso h).inv = cokernel.π (ofLE U V h) := by
  rw [← π_cokernelOfLEImageIso_hom h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

end CategoryTheory.Subobject
