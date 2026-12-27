/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.Submodule.Map
import TauCeti.LinearAlgebra.Submodule.CompleteFiltration
import QPainleve.Order.CompleteLattice

/-! # Powers and intersections under filtration shifts -/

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

namespace Submodule

variable {R M ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
  {P : ι → ℤ → Submodule R M} {F : M ≃ₗ[R] M} {a : ι → ℤ}
  (hf : ∀ i k, (P i k).map F.toLinearMap = P i (k + a i))

include hf

/-- An equivalence shifts intersections by the componentwise degrees. -/
theorem map_iInf_shift (l : ι → ℤ) :
    (⨅ i, P i (l i)).map F.toLinearMap = ⨅ i, P i ((l + a) i) := by
  simp_rw [Pi.add_apply, ← hf]
  exact (Submodule.orderIsoMapComap F).map_iInf _

/-- The smaller lattice imposes the stronger bound at every label. -/
theorem inf_map_iInf_shift (ha : ∀ i, Antitone (P i)) (l : ι → ℤ) :
    (⨅ i, P i (l i)) ⊓ (⨅ i, P i (l i)).map F.toLinearMap =
      ⨅ i, P i (l i + max 0 (a i)) := by
  rw [map_iInf_shift hf, iInf_inf_iInf_eq_iInf_max_of_antitone ha l (l + a)]
  simp [add_max]

end Submodule
