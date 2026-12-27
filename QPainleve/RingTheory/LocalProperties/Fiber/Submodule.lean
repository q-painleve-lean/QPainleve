/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LocalProperties.Fiber.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.Algebra.Module.Submodule.LinearMap.Basic

/-!
# Detecting equality of nested submodules on fibers
-/

public section

open LinearMap

namespace Submodule

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Equality of images in every closed fiber detects equality inside a finite
submodule whose inclusion stays injective in those fibers. -/
theorem eq_of_le_of_baseChange_eq_residueField {U V : Submodule R M} [Module.Finite R V]
    (h : U ≤ V)
    (hi : ∀ (p : Ideal R) [p.IsMaximal], Function.Injective (V.subtype.lTensor p.ResidueField))
    (he : ∀ (p : Ideal R) [p.IsMaximal],
      U.baseChange p.ResidueField = V.baseChange p.ResidueField) :
    U = V := by
  apply (inclusion_surjective_iff h).mp
  apply surjective_of_lTensor_residueField_maximal
  intro p _ x
  have hx : V.subtype.lTensor p.ResidueField x ∈ U.baseChange p.ResidueField := by
    rw [he]
    exact ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := hx
  refine ⟨y, hi p ?_⟩
  rw [← LinearMap.comp_apply, ← lTensor_comp, subtype_comp_inclusion]
  exact hy

end Submodule
