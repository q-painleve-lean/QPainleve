/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.Subfan
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus

/-!
# Basic lemmas for fan subdivisions

Preservation of nonemptiness of cones under subdivisions of fans.
-/

public section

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
