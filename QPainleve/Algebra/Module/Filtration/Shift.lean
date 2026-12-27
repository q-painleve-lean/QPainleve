/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Group.Surjective
import TauCeti.LinearAlgebra.Graded.Shift
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Shifting filtrations

Translate each indexing set by a separate integer. This preserves homogeneous
degrees and reflects preservation of the steps. Iterating an endomorphism
whose degree is bounded above adds the bounds.
-/

public section

namespace QPainleve

variable {ι : Type*} {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M] [Module R M]

/-- Reindex the filtration at i by the corresponding component of the shift. -/
def shiftSteps {α : Type*} (h : ι → ℤ) (P : ι → ℤ → α) : ι → ℤ → α :=
  fun i ↦ TauCeti.Graded.shift (P i) (h i)

variable (h k : ι → ℤ) {α : Type*} (P : ι → ℤ → α)

@[simp] theorem shiftSteps_apply (i : ι) (n : ℤ) : shiftSteps h P i n = P i (n + h i) := by
  exact TauCeti.Graded.shift_apply (P i) (h i) n

@[simp] theorem shiftSteps_zero : shiftSteps 0 P = P := by
  funext i
  exact TauCeti.Graded.shift_zero (P i)

@[simp] theorem shiftSteps_add : shiftSteps h (shiftSteps k P) = shiftSteps (h + k) P := by
  funext i
  exact TauCeti.Graded.shift_shift (P i) (k i) (h i)

/-- A fixed homogeneous action has the same degrees after any reindexing. -/
theorem shiftSteps_map (P : ι → ℤ → Submodule R M) {A : Module.End R M} {w : ι → ℤ}
    (ha : ∀ i n, (P i n).map A = P i (n + w i)) (i : ι) (n : ℤ) :
    (shiftSteps h P i n).map A = shiftSteps h P i (n + w i) := by
  rw [shiftSteps_apply, shiftSteps_apply, ha, add_right_comm]

/-- The same linear map carries every step onto its counterpart after
translation precisely when it did so before translation. In particular
shifting acts identically on the underlying module isomorphisms. -/
@[simp↓]
theorem map_shiftSteps_iff {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M'] {P : ι → ℤ → Submodule R M}
    (h : ι → ℤ) (f : M →ₗ[R] M') (Q : ι → ℤ → Submodule R M') :
    (∀ i n, (shiftSteps h P i n).map f = shiftSteps h Q i n) ↔
      ∀ i n, (P i n).map f = Q i n := by
  simp only [shiftSteps_apply]
  exact Function.surjective_id.forall_apply_add_iff h (fun i n ↦ (P i n).map f = Q i n)

end QPainleve

namespace Module.End

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ℤ → Submodule R M} {X : Module.End R M} {b : ℤ}

/-- The degree shift of an iterate is additive, including negative shifts. -/
theorem pow_mem_shift (h : ∀ s, (P s).map X ≤ P (s + b))
    {s : ℤ} {x : M} (hx : x ∈ P s) (n : ℕ) :
    (X ^ n) x ∈ P (s + n * b) := by
  have he (k : ℕ) : (P (s + k * b)).map X ≤ P (s + (↑(k + 1 : ℕ) : ℤ) * b) := by
    simpa [add_mul, add_assoc] using h (s + k * b)
  simpa using pow_apply_mem_of_map_le (F := fun k ↦ P (s + k * b)) he
    (m := 0) (y := x) (by simpa using hx) n

end Module.End
