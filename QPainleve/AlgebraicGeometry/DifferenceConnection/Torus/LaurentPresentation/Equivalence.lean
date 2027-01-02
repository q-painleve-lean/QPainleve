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
@[expose] def equivalence : Conn ≌ LaurentPresentation.{u, u} q :=
  (fullyFaithfulRestriction q hI).equivalenceOfObjIso
    (G := glue q hI) (restrictionGlueIso q hI)

instance : (Uq).IsEquivalence := (equivalence q hI).isEquivalence_functor

local notation "ℰ" => equivalence q hI

@[simp] theorem equivalence_functor : (ℰ).functor = Uq := by rfl

@[simp] theorem equivalence_inverse_obj : (ℰ).inverse.obj X = G(X) := by rfl

@[simp] theorem equivalence_counitIso_app : (ℰ).counitIso.app X = ε(X) := by
  exact (fullyFaithfulRestriction q hI).equivalenceOfObjIso_counitIso_app
    (G := glue q hI) (restrictionGlueIso q hI) X

@[simp] theorem equivalence_counit_app : (ℰ).counit.app X = (ε(X)).hom := by
  exact congrArg Iso.hom (equivalence_counitIso_app q hI X)

@[simp] theorem equivalence_counitInv_app : (ℰ).counitInv.app X = (ε(X)).inv := by
  exact congrArg Iso.inv (equivalence_counitIso_app q hI X)

variable {X Y}

local notation "ff" => fullyFaithfulRestriction q hI

/-- On the Laurent module the inverse functor acts by the given linear map. -/
@[simp↓] theorem gluedLaurentEquiv_inverse_map_app (f : X ⟶ Y) (x : H(G(X))) :
    e(Y) (((ℰ).inverse.map f).hom.hom.hom.app U x) = f.linear (e(X) x) := by
  have he : (ℰ).inverse.map f = (ff).preimage ((ε(X)).hom ≫ f ≫ (ε(Y)).inv) :=
    (ff).equivalenceOfObjIso_inverse_map (G := glue q hI) (restrictionGlueIso q hI) f
  rw [he]
  change e(Y) (((ff).preimage ((ε(X)).hom ≫ f ≫ (ε(Y)).inv)).hom.hom.hom.app U x) = _
  rw [fullyFaithfulRestriction_preimage_app, comp_linear, comp_linear,
    restrictionGlueIso_hom_linear, restrictionGlueIso_inv_linear]
  exact (e(Y)).apply_symm_apply _

/-- The horizontal map produced by the inverse equivalence is the
usual extension of the Laurent-linear map on polynomial lattices. -/
@[simp] theorem equivalence_inverse_map_hom (f : X ⟶ Y) :
    ((ℰ).inverse.map f).hom.hom.hom = X.lattices.glueMap Y.lattices f.linear f.mapsTo := by
  apply (X.lattices.eq_glueMap_iff Y.lattices f.linear f.mapsTo _).mpr
  ext x
  apply Y.lattices.gluedLaurentEquiv.injective
  erw [AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
  exact (gluedLaurentEquiv_inverse_map_app q hI f x).trans
    (X.lattices.gluedLaurentEquiv_gluedTorusMap Y.lattices f.linear x).symm

variable (E : RelativeDifferenceConnection (qShift R q).hom I)

private theorem equivalence_unit_app :
    (ℰ).unit.app E = (ff).preimage (X := E) (Y := G(L(E))) (ε(L(E))).inv := by rfl

private theorem equivalence_unitInv_app :
    (ℰ).unitInv.app E = (ff).preimage (X := G(L(E))) (Y := E) (ε(L(E))).hom := by rfl

/-- The unit identifies the original Laurent coordinates with those
of the glued bundle. -/
@[simp↓] theorem equivalence_unit_app_apply (x : H(E)) :
    ((ℰ).unit.app E).hom.hom.hom.app U x = (e(L(E))).symm x := by
  rw [equivalence_unit_app]
  exact (fullyFaithfulRestriction_preimage_app q hI (E := E) (F := G(L(E))) (ε(L(E))).inv x).trans
    (LinearMap.congr_fun (restrictionGlueIso_inv_linear q hI L(E)) x)

@[simp↓] theorem equivalence_unitInv_app_apply (x : H(G(L(E)))) :
    ((ℰ).unitInv.app E).hom.hom.hom.app U x = e(L(E)) x := by
  rw [equivalence_unitInv_app]
  exact (fullyFaithfulRestriction_preimage_app q hI (E := G(L(E))) (F := E) (ε(L(E))).hom x).trans
    (LinearMap.congr_fun (restrictionGlueIso_hom_linear q hI L(E)) x)

attribute [local instance] sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

local instance (M : (projectiveLine R).Modules) :
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := isScalarTower_laurentModule R M 0

/-- A Laurent equivalence from a presentation to sections of a given
connection extends uniquely to a horizontal isomorphism if and only if
it intertwines the shift and identifies the two chart images. -/
theorem existsUnique_iso_glue_app_eq_iff (e : X.carrier ≃ₗ[R[T;T⁻¹]] H(E)) :
    (∃! φ : G(X) ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x = e (e(X) x)) ↔
      Function.Semiconj e X.shift L(E).shift ∧
        ∀ i, e '' (X.lattices.chart i : Set X.carrier) = chartRange R M(E) i := by
  let v : H(G(X)) ≃ₗ[R[T;T⁻¹]] H(E) := (e(X)).trans e
  let u := v.toLinearMap.restrictScalars R
  let t := torusIsoEquiv R q hI G(X) E
  have hc : (∃! φ : G(X) ≅ E, ∀ x, φ.hom.hom.hom.hom.app U x = e (e(X) x)) ↔
      u ∈ (torusAction R q hI G(X)).intertwiners (torusAction R q hI E) ∧
        ∀ i, Set.BijOn u (chartRange R M(G(X)) i) (chartRange R M(E) i) := by
    have hu (φ : G(X) ≅ E) (h : ∀ x, φ.hom.hom.hom.hom.app U x = e (e(X) x)) :
        (t φ).val = u := by
      rw [torusIsoEquiv_apply]
      ext x
      rw [LinearMap.restrictScalars_apply, AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
      exact h x
    constructor
    · rintro ⟨φ, h, -⟩
      exact (hu φ h) ▸ (t φ).property
    · intro h
      refine ⟨t.symm ⟨u, h⟩, ?_, fun φ hφ ↦ t.injective ?_⟩
      · intro x
        rw [← AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
        exact LinearMap.congr_fun (torusIsoEquiv_symm_apply R q hI G(X) E ⟨u, h⟩) x
      · rw [t.apply_symm_apply]
        exact Subtype.ext (hu φ hφ)
  erw [hc, mem_intertwiners_torusAction_iff,
    and_iff_right (map_smul_of_laurentLinear R M(G(X)) M(E) 0 v.toLinearMap)]
  apply and_congr
  · unfold Function.Semiconj
    erw [(e(X)).surjective.forall]
    refine forall_congr' fun x ↦ ?_
    erw [torusAction_F_apply, torusAction_F_apply, ← restriction_obj_shift_apply,
      ← restriction_obj_shift_apply]
    change e (e(X) (L(G(X)).shift x)) = _ ↔ _
    erw [gluedLaurentEquiv_restriction_glue_shift]
    rfl
  · refine forall_congr' fun i ↦ ?_
    erw [← v.toEquiv.image_eq_iff_bijOn, ← X.lattices.gluedLaurentEquiv_image_chartRange,
      Set.image_image]
    rfl

end QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation
