/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-! # Restriction of scalars for bilinear maps and characters -/

public noncomputable section

open CategoryTheory

universe u v w

namespace ModuleCat

section

variable {k : Type u} {R : Type v} [CommRing k] [CommRing R] (f : k →+* R)

variable {A B C : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    [Module R A] [Module R B] [Module R C]

/-- View a bilinear map over the target ring as a bilinear map between the
corresponding restrictions of scalars. -/
@[expose] def restrictScalarsBilinear (b : A →ₗ[R] B →ₗ[R] C) :
    (restrictScalars f).obj (of R A) →ₗ[k] (restrictScalars f).obj (of R B) →ₗ[k]
      (restrictScalars f).obj (of R C) := by
  letI := f.toAlgebra
  letI := Module.compHom A f
  letI := Module.compHom B f
  letI := Module.compHom C f
  have := IsScalarTower.of_compHom k R A
  have := IsScalarTower.of_compHom k R B
  have := IsScalarTower.of_compHom k R C
  exact b.restrictScalars₁₂ k k

@[simp] theorem restrictScalarsBilinear_apply (b : A →ₗ[R] B →ₗ[R] C) (a : A) (x : B) :
    restrictScalarsBilinear f b a x = b a x := by rfl

end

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

variable {R} in
/-- An epimorphism determines the character when the target is faithful. -/
theorem eq_of_epi_restrictScalars_character (χ ψ : A →ₐ[R] R)
    (L N : ModuleCat.{w} R) [FaithfulSMul R N]
    (e : (restrictScalars (χ : A →+* R)).obj L ⟶ (restrictScalars (ψ : A →+* R)).obj N) [Epi e] :
    χ = ψ := by
  ext a
  apply FaithfulSMul.eq_of_smul_eq_smul (α := N)
  intro x
  obtain ⟨y, rfl⟩ := (epi_iff_surjective e).mp inferInstance
    (show (restrictScalars (ψ : A →+* R)).obj N from x)
  have h := e.hom.map_smul (algebraMap R A (χ a)) y
  simp only [restrictScalars.smul_def, AlgHom.coe_toRingHom, AlgHom.commutes] at h
  exact h.symm.trans (e.hom.map_smul a y)

end ModuleCat
