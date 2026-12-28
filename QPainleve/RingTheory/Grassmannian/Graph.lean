/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.Grassmannian.Basic
import TauCeti.LinearAlgebra.Prod

/-! # Graphs in the quotient Grassmannian -/

public noncomputable section

open LinearMap
open scoped Module.Grassmannian

namespace Module.Grassmannian

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] {r : ℕ} [Module.Finite R V] [Module.Projective R V]
    (hv : ∀ p, rankAtStalk (R := R) V p = r) (D : W →ₗ[R] V)

/-- The graph x = D y, in the order V × W, as a subbundle of corank r. -/
def graphRight : G(r, V × W; R) :=
  ofSurjective (LinearMap.id.coprod (-D))
    (LinearMap.surjective_coprod_of_surjective_left (-D) Function.surjective_id) hv

theorem toSubmodule_graphRight :
    (graphRight hv D).toSubmodule = ker (LinearMap.id.coprod (-D)) := by
  rw [graphRight, toSubmodule_ofSurjective]

@[simp] theorem mem_graphRight (x : V × W) :
    x ∈ (graphRight hv D).toSubmodule ↔ x.1 = D x.2 := by
  rw [toSubmodule_graphRight, mem_ker]
  simp [← sub_eq_add_neg, sub_eq_zero]

theorem graphRight_injective :
    Function.Injective (graphRight (W := W) hv) := by
  intro D E he
  ext y
  have hx : (D y, y) ∈ (graphRight hv D).toSubmodule := by simp
  rw [he, mem_graphRight] at hx
  exact hx

end Module.Grassmannian
