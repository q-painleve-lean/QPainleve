/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import TauCeti.RingTheory.Flat.Pi

/-!
# The index of a family of filtrations

An index witness consists of a uniform bound and the rank of the kernel
at that bound. The numerical correction uses the sum of the row weights.
-/

public section

namespace Submodule

universe u

variable {ι : Type*} [Fintype ι] {R : Type u} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M]

/-- At one uniform nonpositive cut the diagonal is onto with finite
projective kernel of rank given by the index and the row weights. -/
def HasDiagonalIndex (F : ι → ℤ → Submodule R M) (d : ι → ℕ) (e : ℤ) : Prop :=
  ∃ n r : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) r ∧
    (r : ℤ) = e + n * ∑ i, (d i : ℤ)

variable {F : ι → ℤ → Submodule R M} {d : ι → ℕ} {e : ℤ}

/-- A witness for an arbitrary signed index chooses a uniform nonpositive cut
and a matching nonnegative kernel rank. -/
theorem hasDiagonalIndex_iff :
    HasDiagonalIndex F d e ↔
      ∃ n r : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) r ∧
        (r : ℤ) = e + n * ∑ i, (d i : ℤ) :=
  Iff.rfl

/-- For nonnegative indices the kernel rank need not be quantified separately. -/
theorem hasDiagonalIndex_natCast_iff (k : ℕ) :
    HasDiagonalIndex F d k ↔
      ∃ n : ℕ, HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) (k + n * ∑ i, d i) := by
  unfold HasDiagonalIndex
  refine exists_congr fun n ↦ ?_
  simp only [← Nat.cast_sum, ← Nat.cast_mul, ← Nat.cast_add, Nat.cast_inj, exists_eq_right]

/-- Transport the same witness along a change of ambient coordinates. -/
theorem HasDiagonalIndex.comap_equiv (H : HasDiagonalIndex F d e)
    {N : Type*} [AddCommGroup N] [Module R N] (f : N ≃ₗ[R] M) :
    HasDiagonalIndex (fun i n ↦ (F i n).comap f.toLinearMap) d e := by
  obtain ⟨n, r, hr, he⟩ := H
  exact ⟨n, r, hr.comap_equiv f, he⟩

/-- Flat principal parts at nonpositive cuts suffice for the index
condition to persist under arbitrary scalar extension. -/
theorem HasDiagonalIndex.baseChange (H : HasDiagonalIndex F d e)
    (hfl : ∀ i n, n ≤ 0 → Module.Flat R (M ⧸ F i n))
    (S : Type*) [CommRing S] [Algebra R S] :
    HasDiagonalIndex (fun i n ↦ (F i n).baseChange S) d e := by
  obtain ⟨n, r, hr, he⟩ := H
  have (i : ι) := hfl i (-(n : ℤ)) (by omega)
  exact ⟨n, r, hr.baseChange S, he⟩

end Submodule
