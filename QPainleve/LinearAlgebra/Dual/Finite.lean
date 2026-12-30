/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Finite duals of projective modules over a Noetherian ring -/

public noncomputable section

/-- Over a Noetherian ring, a projective module is finite if and only if its dual
is finite. The evaluation map embeds the module in its double dual. -/
theorem Module.finite_dual_iff_of_projective (R : Type*) [CommRing R] [IsNoetherianRing R]
    {M : Type*} [AddCommGroup M] [Module R M] [Module.Projective R M] :
    Module.Finite R (Module.Dual R M) ↔ Module.Finite R M := by
  constructor
  · intro h
    exact Module.Finite.of_injective _ (Module.eval_apply_injective R)
  · intro h
    infer_instance
