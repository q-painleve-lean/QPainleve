/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.PicardGroup.ActionCharacter
public import TauCeti.Algebra.Category.ModuleCat.Invertible

/-! # Modules which become lines on restriction of scalars -/

public noncomputable section

open CategoryTheory TauCeti

universe u v w

namespace ModuleCat

variable (R : Type u) [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- Restricting along a character and then back to the base recovers
the original module, naturally in the module. -/
def restrictScalarsCharacterIso (χ : A →ₐ[R] R) :
    restrictScalars.{w} (χ : A →+* R) ⋙ restrictScalars (algebraMap R A) ≅ 𝟭 _ :=
  (restrictScalarsComp' _ _ (RingHom.id R) χ.comp_algebraMap.symm).symm ≪≫ restrictScalarsId R

@[simp] theorem restrictScalarsCharacterIso_hom_app_apply (χ : A →ₐ[R] R)
    (L : ModuleCat.{w} R) (x : L) :
    ConcreteCategory.hom (Y := L)
      (X := (restrictScalars (algebraMap R A)).obj ((restrictScalars (χ : A →+* R)).obj L))
      ((restrictScalarsCharacterIso R χ).hom.app L) x = x := by rfl

@[simp] theorem restrictScalarsCharacterIso_inv_app_apply (χ : A →ₐ[R] R)
    (L : ModuleCat.{w} R) (x : L) :
    ConcreteCategory.hom (X := L)
      (Y := (restrictScalars (algebraMap R A)).obj ((restrictScalars (χ : A →+* R)).obj L))
      ((restrictScalarsCharacterIso R χ).inv.app L) x = x := by rfl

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
  let N := (restrictScalars (χ : A →+* R)).obj L
  let : Module R N := Module.compHom N (algebraMap R A)
  have : IsScalarTower R A N := isScalarTower_restrictScalars_algebraMap N
  have : Module.Invertible R N := hL
  symm
  apply (Module.Invertible.eq_actionCharacter_iff R A N χ).mpr
  intro a m
  change χ (algebraMap R A (χ a)) • (show L from m) = χ a • (show L from m)
  rw [χ.commutes]
  rfl

/-- Present the module on its character, using the underlying line itself. -/
def lineCharacterIso :
    M ≅ (restrictScalars (lineCharacter R M hM : A →+* R)).obj
      ((restrictScalars (algebraMap R A)).obj M) :=
  (AddEquiv.toLinearEquiv (M := M)
    (M₂ := ↑((restrictScalars ((lineCharacter R M hM) : A →+* R)).obj
      ((restrictScalars (algebraMap R A)).obj M)))
    (AddEquiv.refl M) fun a m ↦ (algebraMap_lineCharacter_smul R M hM a m).symm).toModuleIso

@[simp] theorem lineCharacterIso_hom_apply (m : M) :
    (lineCharacterIso R M hM).hom m = m := by rfl

@[simp] theorem lineCharacterIso_inv_apply (m : M) :
    (lineCharacterIso R M hM).inv m = m := by rfl

end ModuleCat
