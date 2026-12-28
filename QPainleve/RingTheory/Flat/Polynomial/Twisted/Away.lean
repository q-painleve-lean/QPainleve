/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Twisted.Basic
import QPainleve.RingTheory.Flat.Polynomial.Extension
import QPainleve.RingTheory.Pure.Polynomial

/-! # Projectivity when the shift is only defined off the origin -/

public section

open Polynomial

universe u

namespace Module

variable {R : Type u} {M N : Type*} [CommRing R]
    [AddCommGroup N] [Module R N] {F : Module.End R N} {q : R}
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (hf : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (F.baseChange K))

include hq hf

/-- On any localization of the punctured line, a finitely presented
module carrying a fibrewise injective shift is projective precisely when
it is flat over the base. -/
theorem projective_iff_flat_of_twisted_commute {B : Type*} [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [Module B N] [IsScalarTower R B N] [FinitePresentation B N]
    (hu : IsUnit (algebraMap R[X] B X))
    (h : ∀ x, F (algebraMap R[X] B X • x) = q • algebraMap R[X] B X • F x) :
    Projective B N ↔ Flat R N := by
  rw [projective_iff_of_twisted_commute S hq hf h, and_iff_left_iff_imp]
  intro _ K _ _ _
  obtain ⟨u, he⟩ := hu
  rw [← he]
  exact ((LinearEquiv.smulOfUnit (M := N) u).restrictScalars R).isPure.lTensor_injective K

variable [AddCommGroup M] [Module R M] [Module R[X] M] [IsScalarTower R R[X] M]
    [Module R[X] N] [IsScalarTower R R[X] N]

/-- A polynomial model is projective exactly when its punctured module
is base flat, the coordinate acts injectively, and the first jet is base
flat. Only the punctured module needs a shift. No finiteness of the first
jet or of the punctured module is required separately. -/
theorem projective_polynomial_iff_of_twisted_localization [FinitePresentation R[X] M]
    (f : M →ₗ[R[X]] N) [IsLocalizedModule (Submonoid.powers (X : R[X])) f]
    (h : ∀ x, F ((X : R[X]) • x) = q • (X : R[X]) • F x)
    {P : Type*} [AddCommGroup P] [Module R P] {g : M →ₗ[R] P}
    (he : Function.Exact (Algebra.lsmul R R M (X : R[X])) g) (hg : Function.Surjective g) :
    Projective R[X] M ↔ Flat R N ∧ IsSMulRegular M (X : R[X]) ∧ Flat R P := by
  let S := Submonoid.powers (X : R[X])
  let B := Localization S
  let : Module B N := IsLocalizedModule.module S f
  let : IsScalarTower R[X] B N := IsLocalizedModule.isScalarTower_module (A := B) S f
  have : IsScalarTower R B N := IsScalarTower.of_algebraMap_smul fun r x ↦ by
    rw [IsScalarTower.algebraMap_apply R R[X] B, IsScalarTower.algebraMap_smul,
      IsScalarTower.algebraMap_smul]
  have : FinitePresentation B N :=
    FinitePresentation.of_isBaseChange f (IsLocalizedModule.isBaseChange S B f)
  have : IsLocalization (⊥ : Submonoid R[X]) R[X] := IsLocalization.self bot_le
  have hx := (isPure_lsmul_iff_contentIdeal_eq_top (X : R[X])).mpr contentIdeal_X
  have hu : IsUnit (algebraMap R[X] B X) := IsLocalization.Away.algebraMap_isUnit _
  rw [projective_iff_away_of_exact ⊥ B X f hx he hg,
    projective_iff_flat_of_twisted_commute hq hf S hu (fun x ↦ by
      rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, h])]

end Module
