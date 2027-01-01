/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion

/-! # Flat algebras of finite presentation from an affine open cover -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The coordinate algebras of an affine open cover are flat and finitely
presented over the base, and their spectra jointly cover the base. -/
theorem flat_finitePresentation_forall_exists_mem_range {R : Type u} {ι : Type*} [CommRing R]
    {U : ι → (Spec (.of R)).Opens} (hu : ∀ i, IsAffineOpen (U i))
    (hc : ∀ x : PrimeSpectrum R, ∃ i, x ∈ U i) :
    let A (i : ι) : Type u := Γ(Spec (.of R), U i)
    let (i : ι) : Algebra R (A i) := (Spec.preimage (hu i).fromSpec).hom.toAlgebra
    (∀ i, Module.Flat R (A i)) ∧ (∀ i, Algebra.FinitePresentation R (A i)) ∧
      ∀ x : PrimeSpectrum R, ∃ i, x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (A i))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun x ↦ ?_⟩
  · let φ := (Spec.preimage (hu i).fromSpec).hom
    have : IsOpenImmersion (Spec.map (CommRingCat.ofHom φ)) := by
      dsimp only [φ]
      rw [CommRingCat.ofHom_hom, Spec.map_preimage]
      infer_instance
    exact φ.flat_of_isOpenImmersion
  · change (Spec.preimage (hu i).fromSpec).hom.FinitePresentation
    rw [← LocallyOfFinitePresentation.SpecMap_iff, Spec.map_preimage]
    infer_instance
  · obtain ⟨i, hi⟩ := hc x
    refine ⟨i, ?_⟩
    change x ∈ Set.range (Spec.map (Spec.preimage (hu i).fromSpec))
    rw [Spec.map_preimage, (hu i).range_fromSpec]
    exact hi

end AlgebraicGeometry
