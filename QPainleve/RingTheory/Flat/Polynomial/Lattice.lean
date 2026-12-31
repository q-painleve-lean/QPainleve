/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Flat.Polynomial.Extension
import QPainleve.RingTheory.Flat.Polynomial.Twisted.Away
import QPainleve.RingTheory.Flat.ScalarTower
import QPainleve.RingTheory.Pure.Localization

/-! # The polynomial lattice and its punctured module -/

public section

open Polynomial Module TensorProduct

namespace Submodule

universe u

variable {R : Type u} {M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    (L : Submodule R[X] M) [FinitePresentation R[X] L] [Flat R L]
    [IsLocalizedModule (Submonoid.powers (X : R[X])) L.subtype]
    (B : Type*) [CommRing B] [Algebra R[X] B] [IsLocalization.Away (X : R[X]) B]
    [Module B M] [IsScalarTower R[X] B M]

local notation "z" => (X : R[X])

variable (hpur : (Algebra.lsmul R R ↥L (X : R[X])).IsPure)

include hpur

/-- A pure coordinate action lets projectivity descend from the punctured line. -/
theorem projective_iff_projective_localization_X :
    Projective R[X] L ↔ Projective B M := by
  have hi := (IsLocalizedModule.isPure_away_iff z L.subtype).mpr hpur
  have : IsLocalization (⊥ : Submonoid R[X]) R[X] := IsLocalization.self bot_le
  exact projective_iff_of_geometricFiber_injective ⊥ B (Submonoid.powers z) L.subtype
    (fun K _ _ _ ↦ hi.lTensor_injective K)

variable [Algebra R B] [IsScalarTower R R[X] B] [IsScalarTower R B M]

/-- Geometric torsion is detected by coordinate eigenvectors on the
punctured line. Its absence is equivalent to projectivity of the lattice. -/
theorem projective_iff_no_geometricFiber_eigenvectors_of_isPure_X :
    Projective R[X] ↥L ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K], ∀ (t : K) (x : K ⊗[R] M),
        (Algebra.lsmul R R M (algebraMap R[X] B X)).baseChange K x = t • x → x = 0 := by
  have : FinitePresentation B M := FinitePresentation.of_isBaseChange L.subtype
    (IsLocalizedModule.isBaseChange (Submonoid.powers z) B _)
  have hflat : Flat R M := Flat.of_isLocalizedModule_of_tower (Submonoid.powers z) L.subtype
  rw [L.projective_iff_projective_localization_X B hpur,
    projective_localization_polynomial_iff (Submonoid.powers z), and_iff_right hflat]

/-- If the punctured module carries a fibrewise injective twisted shift,
both models are finite projective. The shift need not preserve the lattice. -/
theorem finite_projective_of_isPure_X_of_twisted_commute {q : R} {T : Module.End R M}
    (hq : ∀ n : ℕ, 0 < n → IsUnit (q ^ n - 1))
    (ht : ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Function.Injective (T.baseChange K))
    (h : ∀ x, T (z • x) = q • z • T x) :
    (Module.Finite R[X] ↥L ∧ Projective R[X] ↥L) ∧ (Module.Finite B M ∧ Projective B M) := by
  have : FinitePresentation B M := FinitePresentation.of_isBaseChange L.subtype
    (IsLocalizedModule.isBaseChange (Submonoid.powers z) B _)
  have hflat : Flat R M := Flat.of_isLocalizedModule_of_tower (Submonoid.powers z) L.subtype
  have he := L.projective_iff_projective_localization_X B hpur
  have hu := IsLocalization.Away.algebraMap_isUnit (S := B) z
  have hm := (projective_iff_flat_of_twisted_commute hq ht (Submonoid.powers z) hu
    (fun x ↦ by rw [IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul, h])).mpr hflat
  exact ⟨⟨inferInstance, he.mpr hm⟩, inferInstance, hm⟩

end Submodule
