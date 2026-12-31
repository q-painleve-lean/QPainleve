/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Spectrum.Prime.AcyclicLocus
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Geometric tests for bijectivity of a linear map -/

public section

open Function Module

universe u

namespace LinearMap

variable {R : Type u} [CommRing R] {M N : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N)

/-- Bijectivity between finite modules with projective target is detected on
geometric fibres, including over a nonreduced base. -/
theorem bijective_iff_forall_geometric
    [Module.Finite R M] [Module.Finite R N] [Projective R N] :
    Bijective f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] [Algebra R K],
      Bijective (f.baseChange K) := by
  constructor
  · intro hf K _ _ _
    exact ((LinearEquiv.ofBijective f hf).baseChange R K M N).bijective
  · intro h
    apply (acyclicLocus_eq_univ_iff f).mp
    apply Set.eq_univ_of_forall
    intro p
    let K := AlgebraicClosure p.asIdeal.ResidueField
    refine (f.mem_acyclicLocus_iff_of_field p K ?_).mpr (h K)
    rw [IsScalarTower.algebraMap_eq R p.asIdeal.ResidueField K,
      RingHom.ker_comp_of_injective _ (algebraMap p.asIdeal.ResidueField K).injective,
      Ideal.ker_algebraMap_residueField]

end LinearMap
