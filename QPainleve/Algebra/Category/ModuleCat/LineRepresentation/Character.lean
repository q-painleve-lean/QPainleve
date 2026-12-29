/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PicardGroup.ActionCharacter
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars

/-! # Modules which become lines on restriction of scalars -/

public noncomputable section

open CategoryTheory

universe u v w

namespace ModuleCat

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]

variable (M : ModuleCat.{w} A)
    (hM : Module.Invertible R ((restrictScalars (algebraMap R A)).obj M))

/-- The character of a module which is invertible over the base. -/
def lineCharacter : A →ₐ[R] R := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Module.Invertible R M := hM
  exact Module.Invertible.actionCharacter R A M

@[simp] theorem algebraMap_lineCharacter_smul (a : A) (m : M) :
    algebraMap R A (lineCharacter R M hM a) • m = a • m := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Module.Invertible R M := hM
  exact Module.Invertible.actionCharacter_smul R A M a m

/-- The character is uniquely specified by the action of its values on the module. -/
theorem eq_lineCharacter_iff (χ : A →ₐ[R] R) :
    χ = lineCharacter R M hM ↔ ∀ (a : A) (m : M), algebraMap R A (χ a) • m = a • m := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Module.Invertible R M := hM
  exact Module.Invertible.eq_actionCharacter_iff R A M χ

/-- The graph ideal is the annihilator of the module. -/
theorem ker_lineCharacter :
    RingHom.ker (lineCharacter R M hM).toRingHom = Module.annihilator A M := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : Module.Invertible R M := hM
  exact Module.Invertible.ker_actionCharacter R A M

/-- The character is preserved by isomorphisms of the original modules. -/
theorem lineCharacter_eq_of_iso {N : ModuleCat.{w} A}
    (hN : Module.Invertible R ((restrictScalars (algebraMap R A)).obj N)) (e : M ≅ N) :
    lineCharacter R M hM = lineCharacter R N hN := by
  let : Module R M := Module.compHom M (algebraMap R A)
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A M := isScalarTower_restrictScalars_algebraMap M
  have : IsScalarTower R A N := isScalarTower_restrictScalars_algebraMap N
  have : Module.Invertible R M := hM
  have : Module.Invertible R N := hN
  exact Module.Invertible.actionCharacter_eq_of_equiv R A M e.toLinearEquiv

/-- On a module obtained by restriction along a character, the
reconstructed character is the original one. -/
@[simp] theorem lineCharacter_restrictScalars (χ : A →ₐ[R] R) (L : ModuleCat.{w} R)
    (hL : Module.Invertible R ((restrictScalars (algebraMap R A)).obj
      ((restrictScalars (χ : A →+* R)).obj L))) :
    lineCharacter R ((restrictScalars (χ : A →+* R)).obj L) hL = χ := by
  symm
  apply (eq_lineCharacter_iff R _ hL χ).mpr
  intro a m
  change χ (algebraMap R A (χ a)) • (show L from m) = χ a • (show L from m)
  rw [χ.commutes]
  rfl

/-- Present the module on its character, using the underlying line itself. -/
def lineCharacterIso :
    M ≅ (restrictScalars (lineCharacter R M hM : A →+* R)).obj
      ((restrictScalars (algebraMap R A)).obj M) :=
  ((lineCharacter R M hM).toRingHom.restrictScalarsIsoOfAddEquiv
    (Z := (restrictScalars (algebraMap R A)).obj M) (W := M)
    (AddEquiv.refl M) (algebraMap_lineCharacter_smul R M hM)).symm

@[simp] theorem lineCharacterIso_hom_apply (m : M) :
    (lineCharacterIso R M hM).hom m = m := by
  erw [lineCharacterIso, Iso.symm_hom, RingHom.restrictScalarsIsoOfAddEquiv_inv_apply]
  rfl

@[simp] theorem lineCharacterIso_inv_apply (m : M) :
    (lineCharacterIso R M hM).inv m = m := by
  erw [lineCharacterIso, Iso.symm_inv, RingHom.restrictScalarsIsoOfAddEquiv_hom_apply]
  rfl

end ModuleCat
