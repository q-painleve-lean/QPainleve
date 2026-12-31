/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.RingTheory.Finiteness.Nakayama

/-! # Annihilators congruent to one -/

public section

open Polynomial Submodule

namespace Module.End

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- If the module is finitely generated over `R[X]` via `T` and `q(T)` acts
surjectively, then `T` has an annihilator congruent to one modulo `q`. -/
theorem exists_dvd_sub_one_and_aeval_eq_zero {T : End R M}
    [Module.Finite R[X] (AEval' T)] {q : R[X]} (hs : Function.Surjective (aeval T q)) :
    ∃ p : R[X], q ∣ p - 1 ∧ aeval T p = 0 := by
  let e := AEval'.of T
  have h : (⊤ : Submodule R[X] (AEval' T)) ≤ Ideal.span {q} • ⊤ := by
    intro x _
    obtain ⟨y, rfl⟩ := e.surjective x
    obtain ⟨z, rfl⟩ := hs y
    rw [show e (aeval T q z) = q • e z from AEval.of_aeval_smul T q z]
    exact smul_mem_smul (Ideal.mem_span_singleton_self q) mem_top
  obtain ⟨p, hp, hz⟩ := exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    _ _ Module.Finite.fg_top h
  refine ⟨p, Ideal.mem_span_singleton.mp hp, LinearMap.ext fun x ↦ e.map_eq_zero_iff.mp ?_⟩
  rw [show e (aeval T p x) = p • e x from AEval.of_aeval_smul T p x]
  exact hz _ mem_top

end Module.End
