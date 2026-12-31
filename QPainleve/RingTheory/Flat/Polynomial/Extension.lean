/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Localization
public import TauCeti.RingTheory.Pure.Basic
import QPainleve.RingTheory.Pure.Polynomial
import QPainleve.RingTheory.Pure.Localization
import QPainleve.RingTheory.Pure.ScalarAction
import Mathlib.RingTheory.LocalProperties.Projective

/-! # Extending projectivity across a missing divisor of the affine line -/

public section

open Polynomial TensorProduct

universe u

namespace Module

variable {R : Type u} {B M N : Type*} [CommRing R] [CommRing B]
    [Algebra R B] [Algebra R[X] B] [IsScalarTower R R[X] B]
    (S : Submonoid R[X]) [IsLocalization S B]
    [AddCommGroup M] [Module R M] [Module B M] [IsScalarTower R B M]
    [AddCommGroup N] [Module R N] [Module B N] [IsScalarTower R B N]
    [FinitePresentation B M]

include S

/-- A fibrewise injection into a flat module on a localized affine line
forces projectivity when the source is finitely presented and base flat.
Only geometric fibres over the coefficient ring are tested. -/
theorem projective_of_geometricFiber_injective [Flat R M] [Flat B N] (f : M →ₗ[B] N)
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective ((f.restrictScalars R).baseChange K)) : Projective B M := by
  refine (projective_localization_polynomial_iff S).mpr ⟨inferInstance, ?_⟩
  intro K _ _ _ c x hx
  let a := algebraMap R[X] B X
  have he : (Algebra.lsmul R R N a).comp (f.restrictScalars R) =
      (f.restrictScalars R).comp (Algebra.lsmul R R M a) := LinearMap.ext fun y ↦
    (map_smul f a y).symm
  have h := (flat_fiber_localization_polynomial_iff (M := N) (K := K) (B := B) S).mp inferInstance
  apply hi K
  rw [map_zero]
  apply h c
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, he, LinearMap.baseChange_comp,
    LinearMap.comp_apply, hx, map_smul]

/-- When localization remains injective on geometric fibres, projectivity
is equivalent on the two sides. No finite presentation of the localized
module is needed as an input. -/
theorem projective_iff_of_geometricFiber_injective [Flat R M]
    (C : Type*) [CommRing C] [Algebra B C]
    [Module C N] [IsScalarTower B C N] (T : Submonoid B) [IsLocalization T C]
    (f : M →ₗ[B] N) [IsLocalizedModule T f]
    (hi : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective ((f.restrictScalars R).baseChange K)) :
    Projective B M ↔ Projective C N := by
  constructor
  · intro h
    exact projective_of_isLocalizedModule T f
  · intro h
    have := (flat_iff_of_isLocalization C T N).mp inferInstance
    exact projective_of_geometricFiber_injective S f hi

/-- A pure embedding over the coefficient ring into a flat module gives
projectivity without a separate base flatness hypothesis. -/
theorem projective_of_isPure [Flat B N] {f : M →ₗ[B] N}
    (hi : (f.restrictScalars R).IsPure) : Projective B M := by
  have : Flat R[X] B := IsLocalization.flat B S
  have : Flat R B := Flat.trans R R[X] B
  have : Flat R N := Flat.trans R B N
  have := hi.flat_of_flat
  exact projective_of_geometricFiber_injective S f fun K _ _ _ ↦ hi.lTensor_injective K

/-- If all denominators act purely over the base on the ring, the module
is projective exactly when its localization is projective and its map
to that localization is pure over the base. -/
theorem projective_iff_localized_and_isPure (C : Type*) [CommRing C] [Algebra B C]
    [Module C N] [IsScalarTower B C N] (T : Submonoid B) [IsLocalization T C]
    (f : M →ₗ[B] N) [IsLocalizedModule T f]
    (ht : ∀ a : T, (Algebra.lsmul R R B (a : B)).IsPure) :
    Projective B M ↔ Projective C N ∧ (f.restrictScalars R).IsPure := by
  constructor
  · intro h
    exact ⟨projective_of_isLocalizedModule T f,
      (IsLocalizedModule.isPure_iff_forall T f).mpr fun a ↦ (ht a).lsmul_of_flat⟩
  · rintro ⟨h, hf⟩
    have := (flat_iff_of_isLocalization C T N).mp inferInstance
    exact projective_of_isPure S hf

/-- Across a parameter that is universally regular over the base, the
extension criterion consists of projectivity away from the parameter,
regularity on the module and base flatness of its cokernel. -/
theorem projective_iff_away_of_exact (C : Type*) [CommRing C] [Algebra B C]
    [Module C N] [IsScalarTower B C N] (a : B) [IsLocalization.Away a C]
    (f : M →ₗ[B] N) [IsLocalizedModule (Submonoid.powers a) f]
    (ha : (Algebra.lsmul R R B a).IsPure)
    {P : Type*} [AddCommGroup P] [Module R P] {g : M →ₗ[R] P}
    (he : Function.Exact (Algebra.lsmul R R M a) g) (hg : Function.Surjective g) :
    Projective B M ↔ Projective C N ∧ IsSMulRegular M a ∧ Flat R P := by
  constructor
  · intro h
    have : Flat R M := ((projective_localization_polynomial_iff S).mp h).1
    have hi : (Algebra.lsmul R R M a).IsPure := ha.lsmul_of_flat
    exact ⟨projective_of_isLocalizedModule (Submonoid.powers a) f, hi.injective,
      hi.flat_of_exact he hg⟩
  · rintro ⟨h, hi, hp⟩
    have := (flat_iff_of_isLocalization C (Submonoid.powers a) N).mp inferInstance
    apply projective_of_isPure S (f := f)
    rw [IsLocalizedModule.isPure_away_iff a f]
    exact LinearMap.isPure_of_exact_of_flat hi he hg

end Module

open Module

namespace LinearMap

variable {R : Type u} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {L : Type*} [AddCommGroup L] [Module R L] [Module R[X] L] [IsScalarTower R R[X] L]
    (f : L →ₗ[R[X]] M) [FinitePresentation R[X] L]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) f]
    (B : Type*) [CommRing B] [Algebra R[X] B] [IsLocalization.Away (X : R[X]) B]
    [Module B M] [IsScalarTower R[X] B M]

local notation "z" => (X : R[X])

variable (hpur : (Algebra.lsmul R R L (X : R[X])).IsPure)

include f hpur

/-- A pure coordinate action lets projectivity descend from the punctured line. -/
theorem projective_iff_projective_localization_X :
    Projective R[X] L ↔ Projective B M := by
  have : IsLocalization (⊥ : Submonoid R[X]) R[X] := IsLocalization.self bot_le
  have ht (a : Submonoid.powers z) : (Algebra.lsmul R R R[X] (a : R[X])).IsPure := by
    obtain ⟨p, n, rfl⟩ := a
    apply (isPure_lsmul_iff_contentIdeal_eq_top _).mpr
    apply (Ideal.eq_top_iff_one _).mpr
    simpa only [coeff_X_pow_self] using (z ^ n).coeff_mem_contentIdeal n
  rw [projective_iff_localized_and_isPure ⊥ B (Submonoid.powers z) f ht,
    IsLocalizedModule.isPure_away_iff z f, and_iff_left hpur]

end LinearMap
