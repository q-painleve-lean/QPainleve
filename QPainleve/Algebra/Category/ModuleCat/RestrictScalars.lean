/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Restriction of scalars along a character and its section -/

public noncomputable section

open CategoryTheory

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

end ModuleCat
