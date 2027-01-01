/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Flat algebras of finite presentation from an affine open cover -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

namespace IsAffineOpen

variable {R : Type u} [CommRing R] {U : (Spec (.of R)).Opens} (hu : IsAffineOpen U)

/-- The coordinate algebra of an affine open in a spectrum is flat over the base ring. -/
theorem flat_fromSpec :
    letI := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Module.Flat R Γ(Spec (.of R), U) := by
  change (Spec.preimage hu.fromSpec).hom.Flat
  rw [← Flat.SpecMap_iff, Spec.map_preimage]
  infer_instance

/-- The coordinate algebra of an affine open in a spectrum is finitely presented. -/
theorem finitePresentation_fromSpec :
    letI := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Algebra.FinitePresentation R Γ(Spec (.of R), U) := by
  change (Spec.preimage hu.fromSpec).hom.FinitePresentation
  rw [← LocallyOfFinitePresentation.SpecMap_iff, Spec.map_preimage]
  infer_instance

/-- Contraction of primes along the coordinate map has image exactly the affine open. -/
theorem range_comap_fromSpec :
    letI := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Set.range (PrimeSpectrum.comap (algebraMap R Γ(Spec (.of R), U))) =
      (U : Set (Spec (.of R))) := by
  change Set.range (Spec.map (Spec.preimage hu.fromSpec)) = _
  rw [Spec.map_preimage, hu.range_fromSpec]

end IsAffineOpen

/-- The coordinate algebras of an affine open cover are flat and finitely
presented over the base, and their spectra jointly cover the base. -/
theorem flat_finitePresentation_forall_exists_mem_range {R : Type u} {ι : Type*} [CommRing R]
    {U : ι → (Spec (.of R)).Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i) :
    let A (i : ι) : Type u := Γ(Spec (.of R), U i)
    let (i : ι) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
    (∀ i, Module.Flat R (A i)) ∧ (∀ i, Algebra.FinitePresentation R (A i)) ∧
      ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))) := by
  refine ⟨fun i ↦ (hu i).flat_fromSpec, fun i ↦ (hu i).finitePresentation_fromSpec, fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := hc x
  refine ⟨i, ?_⟩
  rw [(hu i).range_comap_fromSpec]
  exact hi

end AlgebraicGeometry
