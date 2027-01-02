/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Restriction
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Linearization.Basic
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Maps
public import QPainleve.CategoryTheory.Functor.FullyFaithful

/-!
# Gluing Laurent presentations of relative q-connections

For a fixed torus complement the presentation on Laurent sections is
equivalent to a bundle with a connection there. The inverse glues both
polynomial charts and inverts the linearization of the given shift.
The unit and counit act on sections by the original gluing coordinates.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

open TauCeti.AlgebraicGeometry.projectiveLine

namespace QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation

universe u

variable {R : Type u} [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
local notation "shiftQ" => Iso.hom (qShift R q)
local notation "aff" => IsAffineOpen.inf (isAffineOpen_basicOpen_coord R 0)
  (isAffineOpen_basicOpen_coord R 1)

attribute [local instance] Scheme.algebraOfOver

variable {I : (projectiveLine R).IdealSheafData} (hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

open scoped TorusAtZero

local notation "Conn" => RelativeDifferenceConnection shiftQ I
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf E)
local notation "H(" E ")" => Γ(M(E), U)

local notation "Uq" => restriction q hI
local notation "L(" E ")" => Functor.obj Uq E
local notation "V(" X ")" => PolynomialLattices.bundle (lattices X)
local notation "A(" X ")" => PolynomialLattices.gluedConnection (lattices X) (lattices X)
  (shift X) (bijective X)
local notation "e(" X ")" => PolynomialLattices.gluedLaurentEquiv (lattices X)

variable (X Y : LaurentPresentation.{u, u} q)

/-- Glue the charts and invert the linearization on their overlap. The
underlying sheaf is definitionally the glued sheaf for dependent formulas. -/
@[expose] def glue : Conn :=
  RelativeDifferenceConnection.mk V(X) (isoOnAffineComplement aff hI V(X) A(X))

local notation "G(" X ")" => glue q hI X

@[simp] theorem glue_sheaf : G(X).sheaf = V(X) := by rfl

@[simp] theorem glue_iso :
    G(X).iso = isoOnAffineComplement aff hI V(X) A(X) :=
  mk_iso _ _

@[simp↓] theorem gluedLaurentEquiv_restriction_glue_shift (x : H(G(X))) :
    e(X) (L(G(X)).shift x) = X.shift (e(X) x) := by
  erw [restriction_obj_shift_apply, glue_iso, affineSectionsEquiv_isoOnAffineComplement,
    PolynomialLattices.gluedConnection_symm_apply,
    PolynomialLattices.gluedLaurentEquiv_gluedLinearization_qShiftTorusSections]

/-- Restricting the glued connection recovers both chart lattices and the
shift, by the canonical coordinate map of the polynomial gluing. -/
def restrictionGlueIso : L(G(X)) ≅ X := by
  refine isoMk (X := L(G(X))) (Y := X) (e(X))
    (gluedLaurentEquiv_restriction_glue_shift q hI X) ?_
  intro i
  erw [coe_restriction_obj_chart]
  exact X.lattices.gluedLaurentEquiv_image_chartRange i

local notation "ε(" X ")" => restrictionGlueIso q hI X

@[simp] theorem restrictionGlueIso_hom_linear :
    (ε(X)).hom.linear = (e(X)).toLinearMap := by
  erw [restrictionGlueIso, isoMk_hom_linear]

@[simp] theorem restrictionGlueIso_inv_linear :
    (ε(X)).inv.linear = (e(X)).symm.toLinearMap := by
  erw [restrictionGlueIso, isoMk_inv_linear]
  rfl

/-- Relative q-connections with the given torus complement are equivalent
to Laurent presentations. The chosen inverse is polynomial gluing. -/
def equivalence : Conn ≌ LaurentPresentation.{u, u} q :=
  (fullyFaithfulRestriction q hI).equivalenceOfObjIso
    (G := glue q hI) (restrictionGlueIso q hI)

local notation "ℰ" => equivalence q hI

@[simp] theorem equivalence_functor : (ℰ).functor = Uq := by
  exact (fullyFaithfulRestriction q hI).equivalenceOfObjIso_functor (restrictionGlueIso q hI)

@[simp] theorem equivalence_inverse_obj : (ℰ).inverse.obj X = G(X) := by
  exact (fullyFaithfulRestriction q hI).equivalenceOfObjIso_inverse_obj (restrictionGlueIso q hI) X

instance : (Uq).IsEquivalence := by
  rw [← equivalence_functor q hI]
  exact (ℰ).isEquivalence_functor

/-- The composite on presentations restricts the bundle glued from the charts. -/
theorem equivalence_functor_inverse_obj :
    (ℰ).functor.obj ((ℰ).inverse.obj X) = L(G(X)) := by simp

@[simp] theorem equivalence_counitIso_app :
    (ℰ).counitIso.app X = eqToIso (equivalence_functor_inverse_obj q hI X) ≪≫ ε(X) :=
  (fullyFaithfulRestriction q hI).equivalenceOfObjIso_counitIso_app
    (G := glue q hI) (restrictionGlueIso q hI) X

@[simp] theorem equivalence_counit_app :
    (ℰ).counit.app X = eqToHom (equivalence_functor_inverse_obj q hI X) ≫ (ε(X)).hom :=
  congrArg Iso.hom (equivalence_counitIso_app q hI X)

@[simp] theorem equivalence_counitInv_app :
    (ℰ).counitInv.app X = (ε(X)).inv ≫ eqToHom (equivalence_functor_inverse_obj q hI X).symm :=
  congrArg Iso.inv (equivalence_counitIso_app q hI X)

variable {X Y}

local notation "ff" => fullyFaithfulRestriction q hI
local notation "gEq(" X ")" => equivalence_inverse_obj q hI X

/-- On the Laurent module the inverse functor acts by the given linear map. -/
@[simp↓] theorem gluedLaurentEquiv_inverse_map_app (f : X ⟶ Y) (x : H(G(X))) :
    e(Y) ((eqToHom (gEq(X)).symm ≫ (ℰ).inverse.map f ≫ eqToHom (gEq(Y))).hom.hom.hom.app U x) =
      f.linear (e(X) x) := by
  have he : (ℰ).inverse.map f = eqToHom (gEq(X)) ≫
      (ff).preimage ((ε(X)).hom ≫ f ≫ (ε(Y)).inv) ≫ eqToHom (gEq(Y)).symm :=
    (ff).equivalenceOfObjIso_inverse_map (G := glue q hI) (restrictionGlueIso q hI) f
  simp only [he, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id,
    eqToHom_trans_assoc, Category.id_comp]
  rw [fullyFaithfulRestriction_preimage_app, comp_linear, comp_linear,
    restrictionGlueIso_hom_linear, restrictionGlueIso_inv_linear]
  exact (e(Y)).apply_symm_apply _

/-- The horizontal map produced by the inverse equivalence is the
usual extension of the Laurent-linear map on polynomial lattices. -/
@[simp↓] theorem equivalence_inverse_map_hom (f : X ⟶ Y) :
    (eqToHom (gEq(X)).symm ≫ (ℰ).inverse.map f ≫ eqToHom (gEq(Y))).hom.hom.hom =
      X.lattices.glueMap Y.lattices f.linear f.mapsTo := by
  apply (X.lattices.eq_glueMap_iff Y.lattices f.linear f.mapsTo _).mpr
  ext x
  apply Y.lattices.gluedLaurentEquiv.injective
  erw [AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
  exact (gluedLaurentEquiv_inverse_map_app q hI f x).trans
    (X.lattices.gluedLaurentEquiv_gluedTorusMap Y.lattices f.linear x).symm

variable (E : RelativeDifferenceConnection (qShift R q).hom I)

/-- The composite on connections glues the polynomial charts of the restriction. -/
theorem equivalence_inverse_functor_obj :
    (ℰ).inverse.obj ((ℰ).functor.obj E) = G(L(E)) := by simp

/-- The unit identifies the original Laurent coordinates with those
of the glued bundle. -/
@[simp↓] theorem equivalence_unit_app_apply (x : H(E)) :
    ((ℰ).unit.app E ≫ eqToHom (equivalence_inverse_functor_obj q hI E)).hom.hom.hom.app U x =
      (e(L(E))).symm x := by
  change (((ℰ).unitIso.app E).hom ≫
    eqToHom (equivalence_inverse_functor_obj q hI E)).hom.hom.hom.app U x = _
  unfold equivalence
  rw [Functor.FullyFaithful.equivalenceOfObjIso_unitIso_app]
  erw [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
  exact (fullyFaithfulRestriction_preimage_app q hI (E := E) (F := G(L(E))) (ε(L(E))).inv x).trans
    (LinearMap.congr_fun (restrictionGlueIso_inv_linear q hI L(E)) x)

/-- In Laurent coordinates the inverse unit is the polynomial gluing map. -/
@[simp↓] theorem equivalence_unitInv_app_apply (x : H(G(L(E)))) :
    (eqToHom (equivalence_inverse_functor_obj q hI E).symm ≫
      (ℰ).unitInv.app E).hom.hom.hom.app U x =
      e(L(E)) x := by
  change (eqToHom (equivalence_inverse_functor_obj q hI E).symm ≫
    ((ℰ).unitIso.app E).inv).hom.hom.hom.app U x = _
  unfold equivalence
  rw [Functor.FullyFaithful.equivalenceOfObjIso_unitIso_app]
  simp only [Iso.trans_inv, eqToIso.inv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Functor.FullyFaithful.preimageIso, Iso.symm_inv]
  exact (fullyFaithfulRestriction_preimage_app q hI (E := G(L(E))) (F := E) (ε(L(E))).hom x).trans
    (LinearMap.congr_fun (restrictionGlueIso_hom_linear q hI L(E)) x)

/-- A Laurent equivalence from a presentation to sections of a given
connection extends uniquely to a horizontal isomorphism if and only if
it intertwines the shift and identifies the two chart images. -/
theorem existsUnique_iso_glue_app_eq_iff (e : X.carrier ≃ₗ[R[T;T⁻¹]] H(E)) :
    (∃! φ : G(X) ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x = e (e(X) x)) ↔
      Function.Semiconj e X.shift L(E).shift ∧
        ∀ i, e '' (X.lattices.chart i : Set X.carrier) = chartRange R M(E) i := by
  let v : L(G(X)).carrier ≃ₗ[R[T;T⁻¹]] L(E).carrier := (e(X)).trans e
  refine Iff.trans ?_ ((existsUnique_iso_hom_linear_eq_iff (X := L(G(X))) (Y := L(E)) v).trans ?_)
  · apply (ff).isoEquiv.existsUnique_congr
    intro φ
    change _ ↔ ((Uq).map φ.hom).linear = v.toLinearMap
    rw [LinearMap.ext_iff]
    refine forall_congr' fun x ↦ ?_
    erw [restriction_map_linear_apply]
    rfl
  · apply and_congr
    · unfold Function.Semiconj
      erw [(e(X)).surjective.forall]
      refine forall_congr' fun x ↦ ?_
      change e (e(X) (L(G(X)).shift x)) = _ ↔ _
      erw [gluedLaurentEquiv_restriction_glue_shift]
      rfl
    · refine forall_congr' fun i ↦ ?_
      rw [coe_restriction_obj_chart, coe_restriction_obj_chart]
      erw [← X.lattices.gluedLaurentEquiv_image_chartRange, Set.image_image]
      rfl

end QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation
