/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.LineRepresentation.Character
public import QPainleve.Algebra.Category.ModuleCat.RestrictScalars

/-! # Presentations by a character and an invertible module -/

public section

open CategoryTheory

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

/-- An isomorphism determines the character when the target is faithful. -/
theorem eq_of_iso_restrictScalars_character (χ ψ : A →ₐ[R] R)
    (L N : ModuleCat.{w} R) [FaithfulSMul R N]
    (e : (restrictScalars (χ : A →+* R)).obj L ≅ (restrictScalars (ψ : A →+* R)).obj N) :
    χ = ψ := by
  ext a
  apply FaithfulSMul.eq_of_smul_eq_smul (α := N)
  intro x
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective (show (restrictScalars (ψ : A →+* R)).obj N from x)
  have h := e.hom.hom.map_smul (algebraMap R A (χ a)) y
  simp only [restrictScalars.smul_def, AlgHom.coe_toRingHom, AlgHom.commutes] at h
  exact h.symm.trans (e.hom.hom.map_smul a y)

/-- An algebra module is invertible over the base if and only if it
is a line with the action given by a character. -/
theorem invertible_restrictScalars_iff_exists (R : Type u) [CommRing R]
    [Algebra R A] (M : ModuleCat.{w} A) :
    Module.Invertible R ((restrictScalars (algebraMap R A)).obj M) ↔
      ∃ χ : A →ₐ[R] R, ∃ L : ModuleCat.{w} R, Module.Invertible R L ∧
        Nonempty (M ≅ (restrictScalars (χ : A →+* R)).obj L) := by
  constructor
  · intro hM
    exact ⟨lineCharacter R M hM, _, hM, ⟨lineCharacterIso R M hM⟩⟩
  rintro ⟨χ, L, hL, ⟨e⟩⟩
  have := invertible_restrictScalars_character χ L
  exact Module.Invertible.congr ((restrictScalars (algebraMap R A)).mapIso e.symm).toLinearEquiv

/-- An algebra module is invertible over the base if and only if it
is a line with the action given by a unique character. -/
theorem invertible_restrictScalars_iff_existsUnique (R : Type u) [CommRing R]
    [Algebra R A] (M : ModuleCat.{w} A) :
    Module.Invertible R ((restrictScalars (algebraMap R A)).obj M) ↔
      ∃! χ : A →ₐ[R] R, ∃ L : ModuleCat.{w} R, Module.Invertible R L ∧
        Nonempty (M ≅ (restrictScalars (χ : A →+* R)).obj L) := by
  rw [invertible_restrictScalars_iff_exists]
  refine ⟨?_, ExistsUnique.exists⟩
  rintro ⟨χ, L, hL, ⟨e⟩⟩
  refine ⟨χ, ⟨L, hL, ⟨e⟩⟩, ?_⟩
  rintro ψ ⟨N, _, ⟨a⟩⟩
  exact eq_of_iso_restrictScalars_character ψ χ N L (a.symm ≪≫ e)

end ModuleCat
