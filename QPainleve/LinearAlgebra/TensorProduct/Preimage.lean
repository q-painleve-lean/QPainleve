/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Kernel

/-! # Base change of inverse images of submodules -/

public section

open LinearMap

namespace Submodule

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Pulling a submodule back along a map that is surjective modulo that
submodule commutes with arbitrary scalar extension. -/
theorem baseChange_comap_of_surjective_mkQ_comp (S : Type*) [Ring S] [Algebra R S]
    (Q : Submodule R N) (f : M →ₗ[R] N) (hf : Function.Surjective (Q.mkQ ∘ₗ f)) :
    (Q.comap f).baseChange S = (Q.baseChange S).comap (f.baseChange S) := by
  have hQ : ker (Q.mkQ.baseChange S) = Q.baseChange S := by
    rw [ker_baseChange_of_surjective S _ Q.mkQ_surjective, ker_mkQ]
  rw [← hQ, ← ker_comp, ← LinearMap.baseChange_comp, ker_baseChange_of_surjective S _ hf,
    ker_comp, ker_mkQ]

end Submodule
