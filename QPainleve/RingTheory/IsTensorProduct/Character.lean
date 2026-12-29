/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.IsTensorProduct.Pushout

/-!
# Base change of algebra characters along pushouts

A section of an affine morphism pulls back along every change of base.
Its defining ideal extends without any flatness condition. We work with
a pushout rather than a fixed tensor product presentation so the same
formulas apply to towers of changes of rings.
-/

public noncomputable section

namespace Algebra.IsPushout

section Semiring

variable (R A S B : Type*) [CommSemiring R] [CommSemiring A] [CommSemiring S] [CommSemiring B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

variable {R A} in
/-- The character of the pullback of a section. -/
def baseChangeCharacter (χ : A →ₐ[R] R) : B →ₐ[S] S :=
  lift S ((Algebra.ofId R S).comp χ)

@[simp]
theorem baseChangeCharacter_algebraMap (χ : A →ₐ[R] R) (a : A) :
    baseChangeCharacter S B χ (algebraMap A B a) = algebraMap R S (χ a) :=
  lift_algebraMap ((Algebra.ofId R S).comp χ) a

/-- A character on the pushout is determined by its values on the original algebra. -/
theorem eq_baseChangeCharacter_iff (χ : A →ₐ[R] R) (ψ : B →ₐ[S] S) :
    ψ = baseChangeCharacter S B χ ↔ ∀ a, ψ (algebraMap A B a) = algebraMap R S (χ a) := by
  refine ⟨fun h a ↦ h.symm ▸ baseChangeCharacter_algebraMap R A S B χ a, fun h ↦ ?_⟩
  apply algHom_ext' (R := R) (S := A)
  ext a
  exact (h a).trans (baseChangeCharacter_algebraMap R A S B χ a).symm

/-- The identity change of base fixes the character. -/
@[simp]
theorem baseChangeCharacter_self (χ : A →ₐ[R] R) : baseChangeCharacter R A χ = χ := by
  ext a
  exact baseChangeCharacter_algebraMap R A R A χ a

/-- Composition of arbitrary changes of base sends characters to the
same character as the direct change of base. -/
theorem baseChangeCharacter_comp
    (T C : Type*) [CommSemiring T] [CommSemiring C] [Algebra R T] [Algebra S T]
    [IsScalarTower R S T] [Algebra R C] [Algebra S C] [Algebra A C] [Algebra B C] [Algebra T C]
    [IsScalarTower R A C] [IsScalarTower R T C] [IsScalarTower A B C]
    [IsScalarTower S B C] [IsScalarTower S T C] [Algebra.IsPushout S B T C]
    (χ : A →ₐ[R] R) :
    letI := comp_baseChange R A S B T C
    baseChangeCharacter T C (baseChangeCharacter S B χ) = baseChangeCharacter T C χ := by
  have := comp_baseChange R A S B T C
  apply (eq_baseChangeCharacter_iff R A T C χ _).mpr
  intro a
  rw [IsScalarTower.algebraMap_apply A B C,
    baseChangeCharacter_algebraMap, baseChangeCharacter_algebraMap,
    IsScalarTower.algebraMap_apply R S T]

variable {R A S B} in
/-- The pullback square of the sections themselves is also a pushout. -/
theorem isPushout_baseChangeCharacter (χ : A →ₐ[R] R) :
    let := χ.toRingHom.toAlgebra
    let := (baseChangeCharacter S B χ).toRingHom.toAlgebra
    let := ((algebraMap R S).comp χ.toRingHom).toAlgebra
    let : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
      (baseChangeCharacter_algebraMap R A S B χ a).symm
    Algebra.IsPushout A R B S := by
  intro _ _ _ _ _
  have : IsScalarTower R A R := .of_algebraMap_eq fun r ↦ (χ.commutes r).symm
  have : IsScalarTower R B S := .of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R S B]
    exact ((baseChangeCharacter S B χ).commutes _).symm
  exact (Algebra.IsPushout.comp_iff R A S B).mp inferInstance

end Semiring

variable (R A S B : Type*) [CommRing R] [CommRing A] [CommRing S] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [Algebra.IsPushout R A S B]

/-- The ideal cutting out the pulled back character is the extension
of the original ideal, including over nonreduced bases. -/
theorem ker_baseChangeCharacter (χ : A →ₐ[R] R) :
    RingHom.ker (baseChangeCharacter S B χ).toRingHom =
      (RingHom.ker χ.toRingHom).map (algebraMap A B) := by
  let := χ.toRingHom.toAlgebra
  let := (baseChangeCharacter S B χ).toRingHom.toAlgebra
  let := ((algebraMap R S).comp χ.toRingHom).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A B S := IsScalarTower.of_algebraMap_eq fun a ↦
    (baseChangeCharacter_algebraMap R A S B χ a).symm
  have := isPushout_baseChangeCharacter (S := S) (B := B) χ
  exact ker_algebraMap_of_surjective A R B S fun r ↦ ⟨algebraMap R A r, χ.commutes r⟩

end Algebra.IsPushout
