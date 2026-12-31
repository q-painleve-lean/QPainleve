/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Exact.Finiteness
import TauCeti.RingTheory.Finiteness.Finsupp

/-! # Finite cokernel of a composite with finite second kernel -/

public section

namespace LinearMap

variable {R M N W : Type*} [Ring R] [IsNoetherianRing R]
    [AddCommMonoid M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup W] [Module R W]

/-- When the second map has finite kernel over a Noetherian ring, the
composite has finite cokernel exactly when both maps do. -/
theorem finite_quotient_range_comp_iff (f : M →ₗ[R] N) (g : N →ₗ[R] W)
    [Module.Finite R (ker g)] :
    Module.Finite R (W ⧸ range (g ∘ₗ f)) ↔
      Module.Finite R (N ⧸ range f) ∧ Module.Finite R (W ⧸ range g) := by
  let := Module.addCommMonoidToAddCommGroup R (M := M)
  constructor
  · intro h
    exact ⟨f.finite_cokernel_of_comp g, Module.Finite.of_surjective _
      (Submodule.factor_surjective (range_comp_le_range f g))⟩
  · rintro ⟨hf, hg⟩
    exact Module.Finite.quotient_range_comp f g

end LinearMap
