/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.FittingIdeal.Modulo
import TauCeti.Algebra.Module.Equiv.Basic

/-! # Shifted determinantal ideals of an endomorphism -/

public section

open LinearMap Submodule

namespace Module

/-- An intertwiner which is an isomorphism preserves all shifted minors. -/
theorem End.minorsIdeal_range_sub_scalar_congr {R M N : Type*}
    [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {T : End R M} {U : End R N} (e : M ≃ₗ[R] N) (he : Function.Semiconj e T U)
    (a : R) (k : ℕ) :
    (range (U - a • 1)).minorsIdeal k = (range (T - a • 1)).minorsIdeal k := by
  rw [← e.map_range_of_intertwine e (T - a • 1) (U - a • 1) (fun x ↦ by simp [he x]),
    minorsIdeal_map_equiv]

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The two shifted images have identical determinantal ideals modulo
the difference of the eigenvalues, in every size. -/
theorem End.minorsIdeal_range_sub_scalar_sup (T : End R M) (a b : R) (k : ℕ) :
    (range (T - a • 1)).minorsIdeal k ⊔ Ideal.span {b - a} =
      (range (T - b • 1)).minorsIdeal k ⊔ Ideal.span {b - a} := by
  apply minorsIdeal_range_sup_eq
  intro x
  change (T x - a • x) - (T x - b • x) ∈ _
  rw [sub_sub_sub_cancel_left, ← sub_smul]
  exact smul_mem_smul (Ideal.subset_span (Set.mem_singleton _)) mem_top

end Module
