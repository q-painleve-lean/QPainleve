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

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Subobject hiding pullback
open TauCeti SubquotientPresentation
open CategoryTheory.Limits hiding pullback
open AlgebraicGeometry.Scheme.Modules

universe u

variable {Y T : Scheme.{u}} (f : T ⟶ Y) {M E : Y.Modules}

namespace AlgebraicGeometry.Scheme.Modules

private def pulledEpi (U : Subobject M) :
    (pullback f).obj (U : Y.Modules) ⟶ (pulled f U : T.Modules) :=
  factorThruImageSubobject ((pullback f).map U.arrow) ≫
    (Subobject.isoOfEq _ _ (pulled_eq_imageSubobject f U).symm).hom

private instance (U : Subobject M) : Epi (pulledEpi f U) := by
  unfold pulledEpi
  infer_instance

private theorem pulledEpi_arrow (U : Subobject M) :
    pulledEpi f U ≫ (pulled f U).arrow = (pullback f).map U.arrow := by
  simp only [pulledEpi, Category.assoc, Subobject.isoOfEq, ofLE_arrow, imageSubobject_arrow_comp]

/-- Identify the pullback of a quotient with the quotient of pulled
subobjects when the larger inclusion stays monic. -/
def pulledCokernelIso {U V : Subobject M} (h : U ≤ V)
    (hv : Mono ((pullback f).map V.arrow)) :
    (pullback f).obj (cokernel (ofLE U V h)) ≅
      cokernel (ofLE _ _ (pulled_mono f h)) :=
  PreservesCokernel.iso (pullback f) _ ≪≫
    cokernel.mapIso _ (pulledEpi f U ≫ ofLE _ _ (pulled_mono f h))
      (Iso.refl _) (pulledIso f V hv) (by
      apply (cancel_mono (pulled f V).arrow).mp
      rw [Category.assoc, pulledIso_hom_arrow, ← Functor.map_comp, ofLE_arrow,
        Iso.refl_hom, Category.id_comp, Category.assoc, ofLE_arrow, pulledEpi_arrow]) ≪≫
      cokernelEpiComp (ofLE _ _ (pulled_mono f h)) (pulledEpi f U)

/-- The comparison respects the quotient projections. -/
@[reassoc (attr := simp)]
theorem map_π_pulledCokernelIso_hom {U V : Subobject M} (h : U ≤ V)
    (hv : Mono ((pullback f).map V.arrow)) :
    (pullback f).map (cokernel.π (ofLE U V h)) ≫ (pulledCokernelIso f h hv).hom =
      (pulledIso f V hv).hom ≫ cokernel.π (ofLE _ _ (pulled_mono f h)) := by
  rw [pulledCokernelIso, Iso.trans_hom, PreservesCokernel.π_iso_hom_assoc,
    Iso.trans_hom, cokernel.mapIso_hom, cokernel.π_desc_assoc, cokernelEpiComp_hom,
    Category.assoc, cokernel.π_desc]

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.SubquotientPresentation

variable (P : SubquotientPresentation M E)
    (hz : Mono ((pullback f).map P.Z.arrow))

/-- The presentation over a new base, retaining the actual pullback
of the quotient as target. -/
def pulledPresentation :
    SubquotientPresentation ((pullback f).obj M) ((pullback f).obj E) where
  B := pulled f P.B
  Z := pulled f P.Z
  le := pulled_mono f P.le
  iso := (pulledCokernelIso f P.le hz).symm ≪≫ (pullback f).mapIso P.iso

@[simp] theorem pulledPresentation_B : (P.pulledPresentation f hz).B = pulled f P.B := by rfl
@[simp] theorem pulledPresentation_Z : (P.pulledPresentation f hz).Z = pulled f P.Z := by rfl

/-- Compare the pulled-back numerator with the upper stage of the new presentation. -/
def pulledPresentationIso :
    (pullback f).obj (P.Z : Y.Modules) ≅ ((P.pulledPresentation f hz).Z : T.Modules) :=
  pulledIso f P.Z hz ≪≫ Subobject.isoOfEq _ _ (pulledPresentation_Z f P hz).symm

@[reassoc (attr := simp)]
theorem pulledPresentationIso_hom_arrow :
    (P.pulledPresentationIso f hz).hom ≫ (P.pulledPresentation f hz).Z.arrow =
      (pullback f).map P.Z.arrow := by
  rw [pulledPresentationIso, Iso.trans_hom, Category.assoc]
  simp only [Subobject.isoOfEq, ofLE_arrow, pulledIso_hom_arrow]

/-- The projection of the new presentation is the pullback of the old one. -/
@[reassoc, simp]
theorem pulledPresentationIso_hom_π :
    (P.pulledPresentationIso f hz).hom ≫ (P.pulledPresentation f hz).π = (pullback f).map P.π := by
  rw [← cokernel_π_iso_hom, ← P.cokernel_π_iso_hom, Functor.map_comp]
  dsimp only [pulledPresentationIso, pulledPresentation, Subobject.isoOfEq,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
  rw [Subobject.ofLE_refl, Category.comp_id]
  erw [← Category.assoc, ← map_π_pulledCokernelIso_hom f P.le hz,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- Pullback commutes with the inverse-image correspondence. No flatness
or injectivity assumption on the intermediate step is needed. -/
theorem pulled_preimage (S : Subobject E) :
    pulled f (P.preimage S) = (P.pulledPresentation f hz).preimage (pulled f S) := by
  let Q := P.pulledPresentation f hz
  let L := P.preimage S
  let R := imageSubobject ((pullback f).map L.arrow)
  have hL : R ≤ Q.Z := by
    rw [show Q.Z = _ from pulledPresentation_Z f P hz]
    rw [show R = pulled f L from (pulled_eq_imageSubobject f L).symm]
    exact pulled_mono f (P.preimage_le_Z S)
  have he : (factorThruImageSubobject ((pullback f).map L.arrow)) ≫
      ofLE R Q.Z hL =
      (pullback f).map (ofLE L P.Z (P.preimage_le_Z S)) ≫ (P.pulledPresentationIso f hz).hom := by
    apply (cancel_mono Q.Z.arrow).mp
    rw [Category.assoc, ofLE_arrow, Category.assoc, pulledPresentationIso_hom_arrow,
      ← Functor.map_comp, ofLE_arrow]
    exact imageSubobject_arrow_comp _
  have hi : imageSubobject (ofLE R Q.Z hL ≫ Q.π) = pulled f S := by
    erw [← imageSubobject_comp_eq_of_epi (factorThruImageSubobject ((pullback f).map L.arrow)),
      ← Category.assoc, he, Category.assoc, pulledPresentationIso_hom_π, ← Functor.map_comp,
      ← preimageπ_arrow, Functor.map_comp, imageSubobject_comp_eq_of_epi, pulled_eq_imageSubobject]
  have hB : Q.B ≤ R := by
    rw [show Q.B = _ from pulledPresentation_B f P hz]
    rw [show R = pulled f L from (pulled_eq_imageSubobject f L).symm]
    exact pulled_mono f (P.B_le_preimage S)
  have hR : Q.preimage (Q.image R) = R := Q.preimage_image hB hL
  have heq (D : Subobject ((pullback f).obj E)) {A : Subobject ((pullback f).obj M)}
      (hA : A ≤ Q.Z) (ht : Q.preimage D = A) :
      imageSubobject (ofLE A Q.Z hA ≫ Q.π) = D := by
    subst A
    rw [← Q.preimageπ_arrow, imageSubobject_comp_eq_of_epi, imageSubobject_mono, mk_arrow]
  rw [pulled_eq_imageSubobject]
  exact hR.symm.trans (congrArg Q.preimage ((heq _ hL hR).symm.trans hi))

/-- Pullback carries any commuting pair of ambient and quotient maps to
a commuting pair for the new presentations. -/
theorem MapsTo.pulledPresentation {M' E' : Y.Modules} {P : SubquotientPresentation M E}
    {Q : SubquotientPresentation M' E'} {b : M ⟶ M'} {a : E ⟶ E'} (h : P.MapsTo Q b a)
    (hz : Mono ((pullback f).map P.Z.arrow))
    (hz' : Mono ((pullback f).map Q.Z.arrow)) :
    (P.pulledPresentation f hz).MapsTo (Q.pulledPresentation f hz')
      ((pullback f).map b) ((pullback f).map a) := by
  obtain ⟨c, hc, hp⟩ := mapsTo_iff.mp h
  apply mapsTo_iff.mpr
  refine ⟨(P.pulledPresentationIso f hz).inv ≫ (pullback f).map c ≫
      (Q.pulledPresentationIso f hz').hom,
    ?_, ?_⟩
  · apply (cancel_epi (P.pulledPresentationIso f hz).hom).mp
    simp only [Iso.hom_inv_id_assoc, Category.assoc,
      pulledPresentationIso_hom_arrow, pulledPresentationIso_hom_arrow_assoc,
      ← Functor.map_comp, hc]
  · apply (cancel_epi (P.pulledPresentationIso f hz).hom).mp
    erw [Category.assoc (P.pulledPresentationIso f hz).inv, Iso.hom_inv_id_assoc, Category.assoc,
      pulledPresentationIso_hom_π, pulledPresentationIso_hom_π_assoc,
      ← Functor.map_comp, hp, Functor.map_comp]

end TauCeti.SubquotientPresentation

namespace TauCeti.SubquotientPresentation

/-- A scalar action on a presented quotient is exactly a lowering condition
on the difference in the ambient module. -/
theorem mapsTo_globalSectionsSmul_iff (P : SubquotientPresentation M E)
    (b : M ⟶ M) (r : Γ(Y, ⊤)) :
    P.MapsTo P b (E.globalSectionsSmul r) ↔
      P.B.Factors (P.Z.arrow ≫ (b - M.globalSectionsSmul r)) := by
  rw [mapsTo_iff]
  constructor
  · rintro ⟨a, ha, hp⟩
    rw [Preadditive.comp_sub, ← ha, ← globalSectionsSmul_naturality,
      ← Preadditive.sub_comp, P.factors_B_iff, Preadditive.sub_comp,
      globalSectionsSmul_naturality, hp, sub_self]
  · intro h
    let a := P.B.factorThru _ h
    refine ⟨a ≫ ofLE _ _ P.le + globalSectionsSmul _ r, ?_, ?_⟩
    · rw [Preadditive.add_comp, Category.assoc, ofLE_arrow, globalSectionsSmul_naturality]
      dsimp only [a]
      rw [factorThru_arrow, Preadditive.comp_sub, sub_add_cancel]
    · rw [Preadditive.add_comp, Category.assoc, ofLE_π, comp_zero, zero_add,
        globalSectionsSmul_naturality]

/-- Subtracting a scalar on both sides preserves the induced action. -/
theorem MapsTo.sub_globalSectionsSmul {P : SubquotientPresentation M E}
    {b : M ⟶ M} {a : E ⟶ E} (h : P.MapsTo P b a) (r : Γ(Y, ⊤)) :
    P.MapsTo P (b - M.globalSectionsSmul r) (a - E.globalSectionsSmul r) := by
  apply mapsTo_iff.mpr
  obtain ⟨c, hc, hp⟩ := mapsTo_iff.mp h
  exact ⟨c - globalSectionsSmul _ r, by rw [Preadditive.sub_comp, hc,
    globalSectionsSmul_naturality, Preadditive.comp_sub], by rw [Preadditive.sub_comp, hp,
    globalSectionsSmul_naturality, Preadditive.comp_sub]⟩

end TauCeti.SubquotientPresentation
