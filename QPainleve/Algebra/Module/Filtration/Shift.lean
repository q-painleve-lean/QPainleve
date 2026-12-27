/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
public import TauCeti.LinearAlgebra.Graded.Shift
import TauCeti.Algebra.Group.Surjective
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-!
# Shifting filtrations

Translate the indices at each label by its own increment. Over a commutative
additive semigroup this preserves the degree of homogeneous maps, and over an
additive group it reflects preservation of the steps. Iterating an endomorphism
whose degree is bounded above adds the bounds.
-/

public section

namespace QPainleve

variable {ι G α : Type*}

/-- Reindex the filtration at i by the corresponding component of the shift. -/
def shiftSteps [Add G] (h : ι → G) (P : ι → G → α) : ι → G → α :=
  fun i ↦ TauCeti.Graded.shift (P i) (h i)

@[simp] theorem shiftSteps_apply [Add G] (h : ι → G) (P : ι → G → α) (i : ι) (n : G) :
    shiftSteps h P i n = P i (n + h i) :=
  TauCeti.Graded.shift_apply (P i) (h i) n

@[simp] theorem shiftSteps_zero [AddZeroClass G] (P : ι → G → α) : shiftSteps 0 P = P := by
  funext i
  exact TauCeti.Graded.shift_zero (P i)

@[simp] theorem shiftSteps_add [AddSemigroup G] (h k : ι → G) (P : ι → G → α) :
    shiftSteps h (shiftSteps k P) = shiftSteps (h + k) P := by
  funext i
  exact TauCeti.Graded.shift_shift (P i) (k i) (h i)

variable {R M M' : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid M'] [Module R M']

/-- Translating the source and target by the same amounts preserves the
degree of a homogeneous map between the two filtered modules. -/
theorem shiftSteps_map [AddCommSemigroup G] (h : ι → G) (P : ι → G → Submodule R M)
    {f : M →ₗ[R] M'} {Q : ι → G → Submodule R M'} {w : ι → G}
    (hf : ∀ i n, (P i n).map f = Q i (n + w i)) (i : ι) (n : G) :
    (shiftSteps h P i n).map f = shiftSteps h Q i (n + w i) := by
  rw [shiftSteps_apply, shiftSteps_apply, hf, add_right_comm]

/-- The same linear map carries every step onto its counterpart after
translation precisely when it did so before translation. In particular
shifting acts identically on the underlying module isomorphisms. -/
@[simp↓]
theorem map_shiftSteps_iff [AddGroup G] {P : ι → G → Submodule R M}
    (h : ι → G) (f : M →ₗ[R] M') (Q : ι → G → Submodule R M') :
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
