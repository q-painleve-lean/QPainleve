/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Character

/-! # Presentations by a character and an invertible module -/

public section

open CategoryTheory TauCeti

universe u v w

namespace ModuleCat

variable {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A]

/-- Restricting a line along a character gives a module which is
invertible over the original base. -/
theorem invertible_restrictScalars_character (χ : A →ₐ[R] R)
    (L : ModuleCat.{w} R) [Module.Invertible R L] :
    Module.Invertible R ((restrictScalars (algebraMap R A)).obj
      ((restrictScalars (χ : A →+* R)).obj L)) :=
  Module.Invertible.congr (M := L) ((restrictScalarsCharacterIso R χ).app L).symm.toLinearEquiv

/-- Two characters giving isomorphic modules on lines must coincide. -/
theorem eq_of_iso_restrictScalars_character (χ ψ : A →ₐ[R] R)
    (L N : ModuleCat.{w} R) [Module.Invertible R L] [Module.Invertible R N]
    (e : (restrictScalars (χ : A →+* R)).obj L ≅ (restrictScalars (ψ : A →+* R)).obj N) :
    χ = ψ := by
  simpa only [lineCharacter_restrictScalars] using lineCharacter_eq_of_iso R _
    (invertible_restrictScalars_character χ L) (invertible_restrictScalars_character ψ N) e

/-- An algebra module is invertible over the base if and only if it
is a line with the action given by a unique character. -/
theorem invertible_restrictScalars_iff_existsUnique (R : Type u) [CommRing R]
    [Algebra R A] (M : ModuleCat.{w} A) :
    Module.Invertible R ((restrictScalars (algebraMap R A)).obj M) ↔
      ∃! χ : A →ₐ[R] R, ∃ L : ModuleCat.{w} R, Module.Invertible R L ∧
        Nonempty (M ≅ (restrictScalars (χ : A →+* R)).obj L) := by
  constructor
  · intro hM
    refine ⟨lineCharacter R M hM, ⟨_, hM, ⟨lineCharacterIso R M hM⟩⟩, ?_⟩
    rintro χ ⟨L, hL, ⟨e⟩⟩
    exact eq_of_iso_restrictScalars_character χ _ L _ (e.symm ≪≫ lineCharacterIso R M hM)
  rintro ⟨χ, ⟨L, hL, ⟨e⟩⟩, -⟩
  have := invertible_restrictScalars_character χ L
  exact Module.Invertible.congr ((restrictScalars (algebraMap R A)).mapIso e.symm).toLinearEquiv

end ModuleCat
