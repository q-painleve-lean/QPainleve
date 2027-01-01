/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Exact.Basic

/-! # Simultaneous lifting along a family of quotient maps -/

public section

open LinearMap Function

namespace Submodule

variable {ι R W : Type*} [Ring R] [AddCommGroup W] [Module R W]
    (P : ι → Submodule R W)

local notation "Δ" => (LinearMap.pi fun i ↦ Submodule.mkQ (P i))

/-- Each row may be prescribed by an independent representative.
Surjectivity means that one representative works for all rows. -/
theorem surjective_pi_mkQ_iff_exists_sub_mem :
    Surjective Δ ↔ ∀ x : ι → W, ∃ y : W, ∀ i, x i - y ∈ P i := by
  have h := Surjective.piMap (f := fun i ↦ ⇑(P i).mkQ) fun i ↦ (P i).mkQ_surjective
  rw [Surjective, h.forall]
  simp only [eq_comm (a := Δ _), funext_iff, LinearMap.pi_apply, Pi.map_apply, mkQ_apply,
    Submodule.Quotient.eq]

/-- The diagonal and the inclusion of the intersection are exact. -/
theorem exact_subtype_pi_mkQ {M : Type*} [AddCommGroup M] [Module R M] (H : ι → Submodule R M) :
    Function.Exact (⨅ i, H i).subtype (LinearMap.pi fun i ↦ (H i).mkQ) := by
  rw [LinearMap.exact_iff, ker_pi, range_subtype]
  simp only [ker_mkQ]

end Submodule
