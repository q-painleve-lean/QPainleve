/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Length
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Module length under bijective base change -/

public section

open scoped TensorProduct

namespace Module

/-- Extending scalars along a bijective algebra map preserves length,
including infinite length. -/
theorem length_tensorProduct_of_bijective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {M : Type*} [AddCommGroup M] [Module R M]
    (h : Function.Bijective (algebraMap R S)) : Module.length S (S ⊗[R] M) = Module.length R M := by
  let e := LinearEquiv.ofBijective (Algebra.linearMap R S) h
  rw [← Module.length_eq_of_surjective h.surjective]
  exact ((TensorProduct.congr e.symm (LinearEquiv.refl R M)).trans
    (TensorProduct.lid R M)).length_eq

end Module
