/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Duality with values in the residue field for modules killed by the maximal ideal -/

public section

namespace IsLocalRing

variable {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]

local notation "κ" => ResidueField R

theorem isSimpleModule_residueField (R : Type*) [CommRing R] [IsLocalRing R] :
    IsSimpleModule R (ResidueField R) :=
  (isSimpleModule_iff_isCoatom (m := maximalIdeal R)).mpr
    (Ideal.isMaximal_def.mp (maximalIdeal.isMaximal R))

variable (h : ∀ r ∈ maximalIdeal R, ∀ x : M, r • x = 0)
include h

/-- Modules annihilated by the maximal ideal are sums of copies of the residue field. -/
theorem isSemisimpleModule_of_maximalIdeal_smul_eq_zero : IsSemisimpleModule R M := by
  have ht : Module.IsTorsionBySet R M (maximalIdeal R) := fun x a ↦ h a a.property x
  let := Ideal.Quotient.field (maximalIdeal R)
  let := ht.module
  exact ht.isSemisimpleModule_iff.mp inferInstance

/-- The residue dual detects vanishing without a finite generation hypothesis. -/
theorem subsingleton_linearMap_residueField_iff :
    Subsingleton (M →ₗ[R] κ) ↔ Subsingleton M := by
  have ht : Module.IsTorsionBySet R M (maximalIdeal R) := fun x a ↦ h a a.property x
  let : Module κ M := ht.module
  have : IsScalarTower R κ M := ht.isScalarTower
  exact (LinearMap.extendScalarsOfSurjectiveEquiv (R := R) (S := κ) (M := M) (N := κ)
    residue_surjective).toEquiv.subsingleton_congr.trans (Module.subsingleton_dual_iff κ)

end IsLocalRing
