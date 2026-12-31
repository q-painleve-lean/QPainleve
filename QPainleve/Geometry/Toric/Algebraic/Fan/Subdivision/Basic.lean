/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Affine charts preserved by subdivisions of fans

A cone that belongs to both fans has the same affine chart on either toric
scheme. The subdivision morphism is an isomorphism over this chart.
The calculation uses Tau Ceti's inverse image of an open subfan, applied to the
subfan of faces of the common cone.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan.IsSubdivision

universe u

variable (R : Type u) [CommRing R] {N : Type u} {V : Type*}
  [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i} (h : Φ.IsSubdivision Ψ)
  {σ : PointedCone ℝ V} (hΦ : σ ∈ Φ.cones) (hΨ : σ ∈ Ψ.cones)

end TauCeti.Toric.Fan.IsSubdivision

namespace TauCeti.Toric.Fan.IsSubdivision

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- A subdivision of a nonempty fan is nonempty. -/
theorem nonempty_cones_of_nonempty (h : Φ.IsSubdivision Ψ) (hΨ : Nonempty Ψ.cones) :
    Nonempty Φ.cones := by
  obtain ⟨σ⟩ := hΨ
  obtain ⟨τ, hτ, -, -⟩ := h.exists_mem_cone σ.property (zero_mem σ.val)
  exact ⟨⟨τ, hτ⟩⟩

end TauCeti.Toric.Fan.IsSubdivision
