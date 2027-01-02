/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Torus.Relative
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover

/-!
# Restriction of relative horizontal maps to the torus

A map of relative q-connections on the projective line is determined
by its restriction to the torus. We characterize restrictions using
only linear maps over the base ring, the two operators and the images
of chart sections. Bijectivity on these images detects isomorphisms.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.projectiveLine

namespace TauCeti.AlgebraicGeometry.RelativeDifferenceConnection

universe u

variable (R : Type u) [CommRing R] (q : Rˣ)

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)
attribute [local instance] Scheme.algebraOfOver sectionsBaseModule

variable {I : (projectiveLine R).IdealSheafData} (hI : I.support.compl =
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 0) ⊓
  Proj.basicOpen (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R 1))

attribute [local instance 50] isScalarTower_sectionsBaseModule

variable {E F : RelativeDifferenceConnection (qShift R q).hom I}

local notation "B(" E ")" => torusAction R q hI E
local notation "M(" E ")" => ObjectProperty.FullSubcategory.obj (sheaf E)
local notation "H(" E ")" => Γ(M(E), U)
local notation "res(" f ")" => LinearMap.restrictScalars R (Hom.appₗ f U)
local notation "L(" E "," i ")" => chartRange R M(E) i
local notation "inj(" E ")" =>
  injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R
    (ObjectProperty.FullSubcategory.property (sheaf E))

/-- A horizontal map is invertible exactly when its restriction
takes each chart image bijectively to the corresponding image. -/
theorem isIso_iff_forall_bijOn_chartRange (f : E ⟶ F) :
    IsIso f ↔ ∀ i, Set.BijOn res(f.hom.hom.hom) (L(E,i)) (L(F,i)) := by
  refine (isIso_iff_of_reflects_iso f
    (forget _ I ⋙ (isFiniteLocallyFree (projectiveLine R)).ι)).symm.trans ?_
  exact f.hom.hom.hom.isIso_iff_forall_bijOn_range_restrict
    (isAffineOpen_basicOpen_coord R) (iSup_basicOpen_coord_eq_top R)
    (inf_basicOpen_coord_le R) inj(E) inj(F)

variable (E F)

/-- Horizontal maps restrict to exactly the intertwiners preserving the
two chart images. The inverse glues a bundle map over the two charts. -/
def torusHomEquiv :
    (E ⟶ F) ≃ {u : H(E) →ₗ[R] H(F) // u ∈ B(E).intertwiners B(F) ∧
      ∀ i, Set.MapsTo u (L(E,i)) (L(F,i))} := by
  let r : (E ⟶ F) → {u : H(E) →ₗ[R] H(F) // u ∈ B(E).intertwiners B(F) ∧
      ∀ i, Set.MapsTo u (L(E,i)) (L(F,i))} := fun f ↦
    ⟨res(f.hom.hom.hom),
      (comm_iff_mem_intertwiners_torusAction R q hI E F f.hom.hom).mp (comm f),
      fun i ↦ f.hom.hom.hom.mapsTo_range_restrict (inf_basicOpen_coord_le R i)⟩
  refine Equiv.ofBijective r ⟨?_, ?_⟩
  · intro f g he
    apply hom_ext
    apply ObjectProperty.hom_ext
    have hu := (existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R inj(F)
      (g.hom.hom.hom.appₗ U)).mpr (r g).property.2
    exact hu.unique ((LinearMap.restrictScalars_inj R _ _).mp (congrArg Subtype.val he)) rfl
  · rintro ⟨u, hu, hm⟩
    have hl := ((mem_intertwiners_torusAction_iff R q hI E F u).mp hu).1
    let g : H(E) →ₗ[Γ(P, U)] H(F) := { toFun := u, map_add' := map_add u, map_smul' := hl }
    obtain ⟨φ, hφ, _⟩ := (existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R inj(F) g).mpr hm
    have h : res(φ) = u := by rw [hφ]; rfl
    refine ⟨homMk (ObjectProperty.homMk φ) ?_, Subtype.ext h⟩
    apply (comm_iff_mem_intertwiners_torusAction R q hI E F _).mpr
    rw [ObjectProperty.homMk_hom, h]
    exact hu

local notation "r(" E "," F ")" => torusHomEquiv R q hI E F

@[simp] theorem torusHomEquiv_apply (f : E ⟶ F) :
    (r(E,F) f).val = res(f.hom.hom.hom) := by rfl

@[simp] theorem torusHomEquiv_symm_apply (u) :
    res(((r(E,F)).symm u).hom.hom.hom) = u.val := by
  rw [← torusHomEquiv_apply R q hI, Equiv.apply_symm_apply]

/-- Every intertwiner bijective on the two chart images lifts uniquely
to an isomorphism, even if bijectivity over the torus was not given. -/
def torusIsoEquiv :
    (E ≅ F) ≃ {u : H(E) →ₗ[R] H(F) // u ∈ B(E).intertwiners B(F) ∧
      ∀ i, Set.BijOn u (L(E,i)) (L(F,i))} where
  toFun e := ⟨res(e.hom.hom.hom.hom),
    (comm_iff_mem_intertwiners_torusAction R q hI E F e.hom.hom.hom).mp (comm e.hom),
    (isIso_iff_forall_bijOn_chartRange R q e.hom).mp inferInstance⟩
  invFun u := by
    let x := (r(E,F)).symm ⟨u.val, u.property.1, fun i ↦ (u.property.2 i).mapsTo⟩
    have : IsIso x := by
      unfold x
      rw [isIso_iff_forall_bijOn_chartRange R q, torusHomEquiv_symm_apply]
      exact u.property.2
    exact asIso x
  left_inv e := by
    apply Iso.ext
    apply (r(E,F)).injective
    apply Subtype.ext
    simp
  right_inv u := by
    apply Subtype.ext
    simp

@[simp] theorem torusIsoEquiv_apply (e : E ≅ F) :
    (torusIsoEquiv R q hI E F e).val = res(e.hom.hom.hom.hom) := by rfl

@[simp] theorem torusIsoEquiv_symm_apply (u) :
    res(((torusIsoEquiv R q hI E F).symm u).hom.hom.hom.hom) = u.val := by
  rw [← torusIsoEquiv_apply R q hI, Equiv.apply_symm_apply]

end TauCeti.AlgebraicGeometry.RelativeDifferenceConnection
