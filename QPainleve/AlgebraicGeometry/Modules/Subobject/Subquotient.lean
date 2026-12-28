/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Abelian.SubquotientPresentation
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image

/-! # Pullback of presented subquotients and intermediate steps -/

public noncomputable section

open CategoryTheory Subobject AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open AlgebraicGeometry.Scheme.Modules

universe u

variable {Y T : Scheme.{u}} (f : T ⟶ Y) {M E : Y.Modules}

namespace AlgebraicGeometry.Scheme.Modules

/-- Identify the pullback of a quotient with the quotient of pulled
subobjects when the two inclusions stay monic. -/
def pulledCokernelIso {U V : Subobject M} (h : U ≤ V)
    (hu : Mono ((pullback f).map U.arrow)) (hv : Mono ((pullback f).map V.arrow)) :
    (pullback f).obj (cokernel (ofLE U V h)) ≅
      cokernel (ofLE _ _ (pulled_mono f h)) :=
  PreservesCokernel.iso (pullback f) _ ≪≫
    cokernel.mapIso _ _ (pulledIso f U hu) (pulledIso f V hv) (by
      apply (cancel_mono (pulled f V).arrow).mp
      rw [Category.assoc, pulledIso_hom_arrow, ← Functor.map_comp, ofLE_arrow,
        Category.assoc, ofLE_arrow, pulledIso_hom_arrow])

/-- The comparison respects the quotient projections. -/
@[reassoc (attr := simp)]
theorem map_π_pulledCokernelIso_hom {U V : Subobject M} (h : U ≤ V)
    (hu : Mono ((pullback f).map U.arrow)) (hv : Mono ((pullback f).map V.arrow)) :
    (pullback f).map (cokernel.π (ofLE U V h)) ≫ (pulledCokernelIso f h hu hv).hom =
      (pulledIso f V hv).hom ≫ cokernel.π (ofLE _ _ (pulled_mono f h)) := by
  rw [pulledCokernelIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    cokernel.mapIso_hom, cokernel.π_desc]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SubquotientPresentation

variable (P : SubquotientPresentation M E)
    (hb : Mono ((pullback f).map P.B.arrow)) (hz : Mono ((pullback f).map P.Z.arrow))

/-- The presentation over a new base, retaining the actual pullback
of the quotient as target. -/
@[expose] def pulledPresentation :
    SubquotientPresentation ((pullback f).obj M) ((pullback f).obj E) where
  B := pulled f P.B
  Z := pulled f P.Z
  le := pulled_mono f P.le
  iso := (pulledCokernelIso f P.le hb hz).symm ≪≫ (pullback f).mapIso P.iso

@[simp] theorem pulledPresentation_B : (P.pulledPresentation f hb hz).B = pulled f P.B := rfl
@[simp] theorem pulledPresentation_Z : (P.pulledPresentation f hb hz).Z = pulled f P.Z := rfl

/-- The projection of the new presentation is the pullback of the old one. -/
@[reassoc, simp]
theorem pulledIso_hom_π :
    (pulledIso f P.Z hz).hom ≫ (P.pulledPresentation f hb hz).π = (pullback f).map P.π := by
  rw [← cokernel_π_iso_hom, ← P.cokernel_π_iso_hom, Functor.map_comp]
  dsimp only [pulledPresentation, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [← Category.assoc, ← map_π_pulledCokernelIso_hom f P.le hb hz,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Pullback commutes with the inverse-image correspondence. No flatness
or injectivity assumption on the intermediate step is needed. -/
theorem pulled_preimage (S : Subobject E) :
    pulled f (P.preimage S) = (P.pulledPresentation f hb hz).preimage (pulled f S) := by
  let Q := P.pulledPresentation f hb hz
  let L := P.preimage S
  let R := imageSubobject ((pullback f).map L.arrow)
  have hL : R ≤ pulled f P.Z := by
    rw [show R = pulled f L from (pulled_eq_imageSubobject f L).symm]
    exact pulled_mono f (P.preimage_le_Z S)
  have he : (factorThruImageSubobject ((pullback f).map L.arrow)) ≫
      ofLE R (pulled f P.Z) hL =
      (pullback f).map (ofLE L P.Z (P.preimage_le_Z S)) ≫ (pulledIso f P.Z hz).hom := by
    apply (cancel_mono (pulled f P.Z).arrow).mp
    rw [Category.assoc, ofLE_arrow, Category.assoc, pulledIso_hom_arrow,
      ← Functor.map_comp, ofLE_arrow]
    exact imageSubobject_arrow_comp _
  have hi : imageSubobject (ofLE R Q.Z hL ≫ Q.π) = pulled f S := by
    erw [← imageSubobject_comp_eq_of_epi (factorThruImageSubobject ((pullback f).map L.arrow)),
      ← Category.assoc, he, Category.assoc, pulledIso_hom_π, ← Functor.map_comp,
      ← preimageπ_arrow, Functor.map_comp, imageSubobject_comp_eq_of_epi, pulled_eq_imageSubobject]
  have hB : Q.B ≤ R := by
    rw [show R = pulled f L from (pulled_eq_imageSubobject f L).symm]
    exact pulled_mono f (P.B_le_preimage S)
  rw [pulled_eq_imageSubobject]
  exact ((congrArg Q.preimage hi.symm).trans
    (Q.preimage_imageSubobject_ofLE hB hL)).symm

/-- Pullback carries any commuting pair of ambient and quotient maps to
a commuting pair for the new presentations. -/
theorem MapsTo.pulledPresentation {M' E' : Y.Modules} {P : SubquotientPresentation M E}
    {Q : SubquotientPresentation M' E'} {b : M ⟶ M'} {a : E ⟶ E'} (h : P.MapsTo Q b a)
    (hb : Mono ((pullback f).map P.B.arrow)) (hz : Mono ((pullback f).map P.Z.arrow))
    (hb' : Mono ((pullback f).map Q.B.arrow)) (hz' : Mono ((pullback f).map Q.Z.arrow)) :
    (P.pulledPresentation f hb hz).MapsTo (Q.pulledPresentation f hb' hz')
      ((pullback f).map b) ((pullback f).map a) := by
  obtain ⟨c, hc, hp⟩ := mapsTo_iff.mp h
  apply mapsTo_iff.mpr
  refine ⟨(pulledIso f P.Z hz).inv ≫ (pullback f).map c ≫ (pulledIso f Q.Z hz').hom,
    ?_, ?_⟩
  · apply (cancel_epi (pulledIso f P.Z hz).hom).mp
    simp only [pulledPresentation_Z, Iso.hom_inv_id_assoc, Category.assoc,
      pulledIso_hom_arrow, pulledIso_hom_arrow_assoc, ← Functor.map_comp, hc]
  · apply (cancel_epi (pulledIso f P.Z hz).hom).mp
    erw [Category.assoc (pulledIso f P.Z hz).inv, Iso.hom_inv_id_assoc, Category.assoc,
      pulledIso_hom_π, pulledIso_hom_π_assoc,
      ← Functor.map_comp, hp, Functor.map_comp]

end TauCeti.SubquotientPresentation
