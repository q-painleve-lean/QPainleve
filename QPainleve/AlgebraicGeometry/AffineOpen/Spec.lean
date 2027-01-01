/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # An affine neighbourhood as a flat algebra of finite presentation -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.IsAffineOpen

variable {R : Type u} [CommRing R] {U : (Spec (.of R)).Opens}

/-- The coordinate algebra of an affine neighbourhood is flat and
finitely presented over the base, and its spectrum covers the given prime. -/
theorem flat_finitePresentation_mem_range (hu : IsAffineOpen U)
    {x : PrimeSpectrum R} (hx : x ∈ U) :
    let A := Γ(Spec (.of R), U)
    let : Algebra R A := (Spec.preimage hu.fromSpec).hom.toAlgebra
    Module.Flat R A ∧ Algebra.FinitePresentation R A ∧
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)) := by
  let f := Spec.preimage hu.fromSpec
  have hf : Spec.map f = hu.fromSpec := Spec.map_preimage _
  refine ⟨?_, ?_, ?_⟩
  · change f.hom.Flat
    rw [← Flat.SpecMap_iff, hf]
    infer_instance
  · change f.hom.FinitePresentation
    rw [← LocallyOfFinitePresentation.SpecMap_iff, hf]
    infer_instance
  · change x ∈ Set.range (Spec.map f)
    rwa [hf, hu.range_fromSpec]

end AlgebraicGeometry.IsAffineOpen
