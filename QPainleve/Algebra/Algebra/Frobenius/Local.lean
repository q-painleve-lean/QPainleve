/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Algebra.Frobenius.Artinian
public import QPainleve.LinearAlgebra.PerfectPairing.ResidueField
import QPainleve.LinearAlgebra.Dual.BaseChange
import QPainleve.LinearAlgebra.PerfectPairing.BaseChange

/-!
# Lifting a perfect multiplication pairing from the closed fiber
-/

public noncomputable section

open IsLocalRing Module Submodule TensorProduct

namespace LinearMap

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

variable [IsLocalRing R] [Module.Finite R A] [Projective R A]

/-- A form giving a perfect pairing on the closed fiber gives one upstairs. -/
theorem isPerfPair_mul_compr₂_iff (t : A →ₗ[R] R) :
    ((mul R A).compr₂ t).IsPerfPair ↔
      (Dual.baseChange (ResidueField R) t).IsFrobeniusFunctional := by
  rw [isPerfPair_iff_residueField, baseChangePairing_mul_compr₂]
  exact ⟨fun h ↦ isFrobeniusFunctional_iff_bijective.mpr h.bijective_left,
    IsFrobeniusFunctional.isPerfPair⟩

/-- A perfect trace exists over the local base if and only if its closed
fiber admits a Frobenius functional. The fiber need not be local. -/
theorem exists_isPerfPair_mul_compr₂_iff (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    [IsLocalRing R] [Module.Finite R A] [Projective R A] :
    (∃ t : A →ₗ[R] R, ((mul R A).compr₂ t).IsPerfPair) ↔
      ∃ φ : Dual (ResidueField R) (ResidueField R ⊗[R] A), φ.IsFrobeniusFunctional := by
  simp_rw [isPerfPair_mul_compr₂_iff]
  exact (Dual.baseChange_surjective_of_surjective (M := A) (R := R)
    (S := ResidueField R) residue_surjective).exists.symm

/-- A finite projective algebra over a local ring has a perfect trace
precisely when each local factor of the closed fiber has simple socle. -/
theorem exists_isPerfPair_mul_compr₂_iff_simple_socle (R A : Type*) [CommRing R]
    [CommRing A] [Algebra R A] [IsLocalRing R] [Module.Finite R A] [Projective R A] :
    (∃ t : A →ₗ[R] R, ((mul R A).compr₂ t).IsPerfPair) ↔
      ∀ p : PrimeSpectrum (ResidueField R ⊗[R] A),
        let B := Localization.AtPrime p.asIdeal
        IsSimpleModule B (torsionBySet B B (maximalIdeal B)) :=
  (exists_isPerfPair_mul_compr₂_iff R A).trans
    (exists_isFrobeniusFunctional_iff_localizations _ _)

end LinearMap
