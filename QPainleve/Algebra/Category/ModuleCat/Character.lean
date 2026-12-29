/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Pushout
public import QPainleve.RingTheory.IsTensorProduct.Character

/-! # Extending modules with scalar action through a character -/

public noncomputable section

open CategoryTheory
open scoped ChangeOfRings TensorProduct

universe u

namespace ModuleCat

variable (R A S B : Type u) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

local notation "P" => extendScalars (algebraMap R S)
local notation "Q" => extendScalars (algebraMap A B)

open Algebra.IsPushout

/-- Extending an action through a character amounts to extending the
underlying module and restricting along the extended character. This holds
for arbitrary modules, including those that are not invertible. -/
def restrictCharacterExtendIso (χ : A →ₐ[R] R) :
    restrictScalars.{u} (χ : A →+* R) ⋙ Q ≅
      P ⋙ restrictScalars (baseChangeCharacter S B χ : B →+* S) := by
  let : Algebra A R := χ.toRingHom.toAlgebra
  let : Algebra B S := (baseChangeCharacter S B χ).toRingHom.toAlgebra
  let : Algebra A S := ((algebraMap R S).comp χ.toRingHom).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
    (baseChangeCharacter_algebraMap R A S B χ a).symm
  have : Algebra.IsPushout A R B S :=
    isPushout_baseChangeCharacter (S := S) (B := B) χ
  exact restrictExtendPushoutIso A R B S

@[simp]
lemma restrictCharacterExtendIso_hom_app_tmul (χ : A →ₐ[R] R) (M : ModuleCat.{u} R)
    (b : B) (m : M) :
    (show (Q).obj ((restrictScalars (χ : A →+* R)).obj M) ⟶
      (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M) from
      (restrictCharacterExtendIso R A S B χ).hom.app M)
      (b ⊗ₜ[A, algebraMap A B] (show (restrictScalars (χ : A →+* R)).obj M from m)) =
      (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M)
        from baseChangeCharacter S B χ b ⊗ₜ[R, algebraMap R S] m) := by
  let : Algebra A R := χ.toRingHom.toAlgebra
  let : Algebra B S := (baseChangeCharacter S B χ).toRingHom.toAlgebra
  let : Algebra A S := ((algebraMap R S).comp χ.toRingHom).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
    (baseChangeCharacter_algebraMap R A S B χ a).symm
  have : Algebra.IsPushout A R B S :=
    isPushout_baseChangeCharacter (S := S) (B := B) χ
  exact restrictExtendPushoutIso_hom_app_tmul A R B S M b m

@[simp]
lemma restrictCharacterExtendIso_inv_app_tmul (χ : A →ₐ[R] R) (M : ModuleCat.{u} R)
    (s : S) (m : M) :
    (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M) ⟶
      (Q).obj ((restrictScalars (χ : A →+* R)).obj M) from
      (restrictCharacterExtendIso R A S B χ).inv.app M)
      (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M)
        from s ⊗ₜ[R, algebraMap R S] m) =
      (algebraMap S B s ⊗ₜ[A, algebraMap A B]
        (show (restrictScalars (χ : A →+* R)).obj M from m)) := by
  have h := restrictCharacterExtendIso_hom_app_tmul R A S B χ M (algebraMap S B s) m
  rw [AlgHom.commutes] at h
  exact (congrArg ((restrictCharacterExtendIso R A S B χ).inv.app M) h.symm).trans
    (((restrictCharacterExtendIso R A S B χ).app M).hom_inv_id_apply _)

lemma restrictCharacterExtendIso_inv_app_one_tmul (χ : A →ₐ[R] R) (M : ModuleCat.{u} R)
    (m : M) :
    (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M) ⟶
      (Q).obj ((restrictScalars (χ : A →+* R)).obj M) from
      (restrictCharacterExtendIso R A S B χ).inv.app M)
      (show (restrictScalars (baseChangeCharacter S B χ : B →+* S)).obj ((P).obj M)
        from (1 : S) ⊗ₜ[R, algebraMap R S] m) =
      ((1 : B) ⊗ₜ[A, algebraMap A B] (show (restrictScalars (χ : A →+* R)).obj M from m)) := by
  simpa only [map_one] using restrictCharacterExtendIso_inv_app_tmul R A S B χ M 1 m

end ModuleCat
