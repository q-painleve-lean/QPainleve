/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image

/-! # Comparing a given subobject with the pullback of a subobject -/

public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} (f : T ⟶ Y)
    {M N : Y.Modules} {U : Subobject M} {V : Subobject N}
    {U' : Subobject ((pullback f).obj M)} {V' : Subobject ((pullback f).obj N)}
    (he : U' = pulled f U) (hm : Mono ((pullback f).map U.arrow))

/-- When pullback preserves the inclusion, a presentation of its image
identifies the presenting module with the actual pullback. -/
def pulledIsoOfEq : (U' : T.Modules) ≅ (pullback f).obj U :=
  Subobject.isoOfEq _ _ he ≪≫ (pulledIso f U hm).symm

@[reassoc (attr := simp)]
theorem pulledIsoOfEq_inv_arrow :
    (pulledIsoOfEq f he hm).inv ≫ U'.arrow = (pullback f).map U.arrow := by
  erw [pulledIsoOfEq, Iso.trans_inv, Category.assoc, Subobject.isoOfEq, Subobject.ofLE_arrow,
    Iso.symm_inv, pulledIso_hom_arrow]

@[reassoc (attr := simp)]
theorem pulledIsoOfEq_hom_arrow :
    (pulledIsoOfEq f he hm).hom ≫ (pullback f).map U.arrow = U'.arrow :=
  ((pulledIsoOfEq f he hm).inv_comp_eq.mp (pulledIsoOfEq_inv_arrow f he hm)).symm

/-- Restrictions of the ambient map on the two schemes agree under comparison. -/
@[reassoc] theorem pulledIsoOfEq_naturality
    (he' : V' = pulled f V) (hm' : Mono ((pullback f).map V.arrow))
    (a : M ⟶ N) (b : (U : Y.Modules) ⟶ V) (b' : (U' : T.Modules) ⟶ V')
    (hb : b ≫ V.arrow = U.arrow ≫ a) (hb' : b' ≫ V'.arrow = U'.arrow ≫ (pullback f).map a) :
    b' ≫ (pulledIsoOfEq f he' hm').hom =
      (pulledIsoOfEq f he hm).hom ≫ (pullback f).map b := by
  apply (cancel_mono ((pullback f).map V.arrow)).mp
  rw [Category.assoc, pulledIsoOfEq_hom_arrow, hb', Category.assoc, ← Functor.map_comp, hb,
    Functor.map_comp, pulledIsoOfEq_hom_arrow_assoc]

end AlgebraicGeometry.Scheme.Modules
