/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi
public import Mathlib.LinearAlgebra.Quotient.Basic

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

end Submodule
