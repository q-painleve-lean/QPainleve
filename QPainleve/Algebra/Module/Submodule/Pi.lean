/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Pi

/-! # Invariant submodules and coordinate kernels -/

public section

open LinearMap

namespace Submodule

/-- An invariant submodule stays invariant after imposing a zero coordinate,
provided the action on that coordinate preserves and reflects zero. -/
theorem image_inf_ker_proj {K₀ ι : Type*} [Semiring K₀] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module K₀ (M i)]
    {F : ∀ i, M i → M i}
    {S : Submodule K₀ (∀ i, M i)} (hS : (fun x i ↦ F i (x i)) '' (S : Set (∀ i, M i)) = S)
    (i : ι) (hi : ∀ x, F i x = 0 ↔ x = 0) :
    (fun x k ↦ F k (x k)) '' (↑(S ⊓ ker (proj i)) : Set (∀ k, M k)) = ↑(S ⊓ ker (proj i)) := by
  let T := fun (y : ∀ k, M k) k ↦ F k (y k)
  let K := ker (proj i : (∀ k, M k) →ₗ[K₀] M i)
  have he : T ⁻¹' (K : Set (∀ k, M k)) = K := by
    ext x
    change F i (x i) = 0 ↔ x i = 0
    exact hi _
  change T '' ((S : Set (∀ k, M k)) ∩ K) = (S : Set (∀ k, M k)) ∩ K
  conv_lhs => rw [← he, Set.image_inter_preimage]
  exact congrArg (· ∩ (K : Set (∀ k, M k))) hS

end Submodule
