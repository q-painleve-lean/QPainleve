/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Submodule.RelativeDimension.Flag
public import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Basic
import TauCeti.RingTheory.Length.Free

/-! # Relative dimensions of flags with scalar factors -/

public section

open Module

namespace Submodule.IsScalarFlag

variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M] {n : ℕ}
    {T : Module.End K M} {c : Fin n → K} {d : Fin n → ℕ} {L P : Submodule K M}
    {F : Fin (n + 1) → Submodule K M} (h : IsScalarFlag T c d L P F)

include h

/-- The two endpoints are commensurable even for an infinite-dimensional
ambient space and repeated scalar values. -/
theorem commensurable : L.Commensurable P := by
  rw [← h.first, ← h.last]
  exact Commensurable.of_succ
    (fun i ↦ .of_le_of_finite (h.monotone (Fin.castSucc_le_succ i)) (h.finite i)) _

/-- The change in relative dimension through the whole flag depends
only on the multiplicities of its factors. -/
theorem lengthIndex_eq_sum : lengthIndex P L = ∑ i, (d i : ℤ) := by
  rw [← h.first, ← h.last, lengthIndex_eq_sum_succ (F := F)
    (fun i ↦ .of_le_of_finite (h.monotone (Fin.castSucc_le_succ i)) (h.finite i))]
  apply Finset.sum_congr rfl
  intro i _
  have := h.finite i
  rw [lengthIndex_of_le (h.monotone (Fin.castSucc_le_succ i)), toNat_length_eq_finrank]
  exact congrArg Nat.cast (by
    simpa only [rankAtStalk_eq_finrank_of_free, Pi.natCast_def, Nat.cast_id] using
      h.rank i (⊥ : PrimeSpectrum K))

end Submodule.IsScalarFlag
