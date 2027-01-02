/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.LaurentPresentation.Basic
public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Restriction
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.PolynomialGluing.Recovery
public import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover

/-!
# The Laurent presentation of a relative q-connection

The inverse linearization acts on torus sections, and the two polynomial
lattices are the images from the affine charts. Restriction is fully faithful
on all horizontal morphisms.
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

local notation "A(" E ")" => affineSectionsEquiv (σ := shiftQ) aff hI (sheaf E) (iso E)
local notation "F(" E ")" => qShiftTorusConnectionEquiv R q M(E) M(E) A(E)

variable {E F : RelativeDifferenceConnection (qShift R q).hom I}

/-- Take Laurent sections and the operator given by the inverse of the
connection applied to shifted sections. The object formula is exposed so
the common Laurent module is definitionally the module of sections. -/
@[expose] def restriction : Conn ⥤ LaurentPresentation.{u, u} q where
  obj E :=
    { carrier := ModuleCat.of R[T;T⁻¹] H(E)
      lattices := PolynomialLattices.ofBundle E.sheaf.property (LinearEquiv.refl _ _)
      shift := (F(E)).val
      bijective := (F(E)).property }
  map {E F} f := by
    have := compatibleSMul_laurentModuleAt R M(E) M(F) 0
    refine ⟨(f.hom.hom.hom.appₗ U).restrictScalars R[T;T⁻¹], ?_, ?_⟩
    · exact (comp_qShiftTorusConnection_eq_iff R q A(E) A(F)
        f.hom.hom.hom (f.hom.hom.hom.appₗ U)).mp
          ((comm_iff_affineSectionsEquiv aff hI E F f.hom.hom).mp (comm f))
    · intro i x hx
      simp only [SetLike.mem_coe, PolynomialLattices.mem_ofBundle_chart] at hx ⊢
      exact AlgebraicGeometry.Scheme.Modules.Hom.mapsTo_range_restrict f.hom.hom.hom
        (inf_basicOpen_coord_le R i) hx
  map_id E := by
    apply Hom.ext
    ext x
    simp only [id_linear, LinearMap.id_apply, LinearMap.restrictScalars_apply,
      AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
    rfl
  map_comp f g := by
    apply Hom.ext
    ext x
    simp only [comp_linear, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
      AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
    rfl

local notation "Uq" => restriction q hI
local notation "L(" E ")" => Functor.obj Uq E

@[simp] theorem restriction_obj_lattices (E : Conn) :
    L(E).lattices = PolynomialLattices.ofBundle E.sheaf.property
      (LinearEquiv.refl R[T;T⁻¹] H(E)) := by rfl

@[simp↓] theorem mem_restriction_obj_chart (E : Conn) (i : Fin 2) (x : H(E)) :
    x ∈ L(E).lattices.chart i ↔ x ∈ chartRange R M(E) i := by
  rw [restriction_obj_lattices]
  exact PolynomialLattices.mem_ofBundle_chart E.sheaf.property (LinearEquiv.refl _ _) i

@[simp↓] theorem coe_restriction_obj_chart (E : Conn) (i : Fin 2) :
    (L(E).lattices.chart i : Set L(E).carrier) = chartRange R M(E) i :=
  Set.ext (mem_restriction_obj_chart q hI E i)

@[simp] theorem restriction_obj_shift_apply (E : Conn) (x : H(E)) :
    L(E).shift x = (A(E)).symm (qShiftTorusSections R q M(E) x) :=
  qShiftTorusConnectionEquiv_apply R q A(E) x

@[simp] theorem restriction_map_linear_apply (f : E ⟶ F) (x : H(E)) :
    ((Uq).map f).linear x = f.hom.hom.hom.app U x :=
  AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply _ _ _

attribute [local instance] sectionsBaseModule
attribute [local instance 50] isScalarTower_sectionsBaseModule

local instance (M : (projectiveLine R).Modules) :
    IsScalarTower R R[T;T⁻¹] Γ(M, U) := isScalarTower_laurentModule R M 0

/-- Recover a horizontal bundle map from a morphism of presentations.
The torus restriction criterion glues the intertwiner across both ends. -/
def fullyFaithfulRestriction : (Uq).FullyFaithful where
  preimage {E F} f := by
    let u : H(E) →ₗ[R[T;T⁻¹]] H(F) := f.linear
    refine (torusHomEquiv R q hI E F).symm ⟨u.restrictScalars R, ?_, ?_⟩
    · refine (mem_intertwiners_torusAction_iff R q hI E F _).mpr
        ⟨map_smul_of_laurentLinear R M(E) M(F) 0 f.linear, ?_⟩
      intro x
      rw [torusAction_F_apply, torusAction_F_apply, ← restriction_obj_shift_apply,
        ← restriction_obj_shift_apply]
      exact f.intertwine x
    · intro i x hx
      exact (mem_restriction_obj_chart q hI F i _).mp
        (f.mapsTo i ((mem_restriction_obj_chart q hI E i x).mpr hx))
  map_preimage {E F} f := by
    apply Hom.ext
    ext x
    erw [restriction_map_linear_apply, ← AlgebraicGeometry.Scheme.Modules.Hom.appₗ_apply]
    exact LinearMap.congr_fun (torusHomEquiv_symm_apply R q hI E F _) x
  preimage_map {E F} f := by
    apply (torusHomEquiv R q hI E F).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    ext x
    rw [torusHomEquiv_apply]
    rfl

@[simp] theorem fullyFaithfulRestriction_preimage_app (f : L(E) ⟶ L(F)) (x : H(E)) :
    ((fullyFaithfulRestriction q hI).preimage f).hom.hom.hom.app U x = f.linear x := by
  rw [← restriction_map_linear_apply q hI, Functor.FullyFaithful.map_preimage]

end QPainleve.AlgebraicGeometry.projectiveLine.LaurentPresentation
