/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Transporting residue representatives through a tensor product -/

public section

namespace TensorProduct

variable {R S B : Type*} [CommSemiring R] [Ring S] [CommRing B]
    [Algebra R S] [Algebra R B] {x : B}

/-- If every element of an algebra comes from the coefficient ring
modulo a parameter, the same holds after extending coefficients. -/
theorem exists_dvd_sub_tmul (h : ∀ b : B, ∃ r : R, x ∣ b - algebraMap R B r)
    (z : B ⊗[R] S) :
    ∃ s : S, algebraMap B (B ⊗[R] S) x ∣ z - 1 ⊗ₜ[R] s := by
  induction z with
  | tmul b s =>
    obtain ⟨r, c, hc⟩ := h b
    refine ⟨r • s, c ⊗ₜ[R] s, ?_⟩
    rw [← smul_tmul, _root_.Algebra.smul_def, mul_one, ← sub_tmul, hc]
    simp
  | add z w hz hw =>
    obtain ⟨s, hs⟩ := hz
    obtain ⟨t, ht⟩ := hw
    exact ⟨s + t, by rw [tmul_add, add_sub_add_comm]; exact dvd_add hs ht⟩

end TensorProduct
