/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Abelian.SubquotientPresentation
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import QPainleve.CategoryTheory.Subobject.Quotient.Map
public import TauCeti.CategoryTheory.Subobject.Cokernel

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

variable (g : T ⟶ Y)

section

variable {S L S' L' : Subobject M} (h : S ≤ L) (h' : S' ≤ L') (u : S ≤ S') (v : L ≤ L')
    (hl : Mono ((pullback g).map L.arrow)) (hl' : Mono ((pullback g).map L'.arrow))

/-- Pullback of a map on subquotients. No monicity is needed for either denominator. -/
@[reassoc (attr := simp)]
theorem map_intervalMap :
    (pullback g).map (intervalMap h h' u v) ≫ (pulledCokernelIso g h' hl').hom =
      (pulledCokernelIso g h hl).hom ≫ intervalMap (pulled_mono g h) (pulled_mono g h')
        (pulled_mono g u) (pulled_mono g v) := by
  rw [← cancel_epi ((pullback g).map (cokernel.π (ofLE _ _ h))), ← Category.assoc,
    ← Functor.map_comp, π_intervalMap, Functor.map_comp, Category.assoc,
    map_π_pulledCokernelIso_hom, map_ofLE_pulledIso_hom_assoc g v hl hl']
  simp

end

variable {I : Type*} {U V : I → Subobject M} (h : U ≤ V)
    (hu : pulled g (⨅ i, U i : Subobject M) = ⨅ i, pulled g (U i))
    (hv : pulled g (⨅ i, V i : Subobject M) = ⨅ i, pulled g (V i))
    (hm : Mono ((pullback g).map (⨅ i, V i : Subobject M).arrow))

local notation "incl" =>
  ((fun i ↦ pulled_mono g (h i)) : (fun i ↦ pulled g (U i)) ≤ (fun i ↦ pulled g (V i)))

/-- Pullback of a quotient of intersections. Only the larger intersection
needs to inject into the ambient sheaf after pullback. -/
def pulledIntersectionQuotientIso :
    (pullback g).obj (cokernel (ofLE _ _ (iInf_mono h))) ≅
      cokernel (ofLE _ _ (iInf_mono (incl))) :=
  pulledCokernelIso g (iInf_mono h) hm ≪≫
    cokernelOfLEIsoOfEq hu hv _ _

@[reassoc (attr := simp)]
theorem map_π_pulledIntersectionQuotientIso_hom :
    (pullback g).map (cokernel.π (ofLE _ _ (iInf_mono h))) ≫
        (pulledIntersectionQuotientIso g h hu hv hm).hom =
      (pulledInfIso g hv hm).hom ≫ cokernel.π (ofLE _ _ (iInf_mono (incl))) := by
  rw [pulledIntersectionQuotientIso, Iso.trans_hom, map_π_pulledCokernelIso_hom_assoc,
    π_cokernelOfLEIsoOfEq_hom, ← Category.assoc]
  congr 1
  rw [← cancel_mono (⨅ i, pulled g (V i) : Subobject _).arrow]
  simp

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
@[reassoc (attr := simp)]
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
  let R := pulled f L
  have hL : R ≤ Q.Z := by
    rw [show Q.Z = _ from pulledPresentation_Z f P hz]
    exact pulled_mono f (P.preimage_le_Z S)
  have he : (pulledEpi f L) ≫
      ofLE R Q.Z hL =
      (pullback f).map (ofLE L P.Z (P.preimage_le_Z S)) ≫ (P.pulledPresentationIso f hz).hom := by
    apply (cancel_mono Q.Z.arrow).mp
    rw [Category.assoc, ofLE_arrow, Category.assoc, pulledPresentationIso_hom_arrow,
      ← Functor.map_comp, ofLE_arrow]
    exact pulledEpi_arrow f L
  have hi : imageSubobject (ofLE R Q.Z hL ≫ Q.π) = pulled f S := by
    erw [← imageSubobject_comp_eq_of_epi (pulledEpi f L),
      ← Category.assoc, he, Category.assoc, pulledPresentationIso_hom_π, ← Functor.map_comp,
      ← preimageπ_arrow, Functor.map_comp, imageSubobject_comp_eq_of_epi, pulled_eq_imageSubobject]
  have hB : Q.B ≤ R := by
    rw [show Q.B = _ from pulledPresentation_B f P hz]
    exact pulled_mono f (P.B_le_preimage S)
  have hR : Q.preimage (Q.image R) = R := Q.preimage_image hB hL
  have heq (D : Subobject ((pullback f).obj E)) {A : Subobject ((pullback f).obj M)}
      (hA : A ≤ Q.Z) (ht : Q.preimage D = A) :
      imageSubobject (ofLE A Q.Z hA ≫ Q.π) = D := by
    subst A
    rw [← Q.preimageπ_arrow, imageSubobject_comp_eq_of_epi, imageSubobject_mono, mk_arrow]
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

/-- Central scalar multiplication intertwines any sheaf presentation. -/
theorem mapsTo_globalSectionsSmul (P : SubquotientPresentation M E) (r : Γ(Y, ⊤)) :
    P.MapsTo P (M.globalSectionsSmul r) (E.globalSectionsSmul r) :=
  mapsTo_iff.mpr ⟨globalSectionsSmul _ r, globalSectionsSmul_naturality _ _,
    globalSectionsSmul_naturality _ _⟩

/-- A scalar action on a presented quotient is exactly a lowering condition
on the difference in the ambient module. -/
theorem mapsTo_globalSectionsSmul_iff (P : SubquotientPresentation M E)
    (b : M ⟶ M) (r : Γ(Y, ⊤)) :
    P.MapsTo P b (E.globalSectionsSmul r) ↔
      P.B.Factors (P.Z.arrow ≫ (b - M.globalSectionsSmul r)) := by
  exact (P.mapsTo_globalSectionsSmul r).mapsTo_iff_factors_sub

end TauCeti.SubquotientPresentation
