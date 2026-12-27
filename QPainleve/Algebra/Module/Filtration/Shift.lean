/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration

/-! # Powers of a filtration-shifting endomorphism -/

public section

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
