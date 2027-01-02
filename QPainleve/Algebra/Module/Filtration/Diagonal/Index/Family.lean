/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Diagonal.Index.Basic
public import QPainleve.LinearAlgebra.Quotient.Diagonal.Rank
import QPainleve.LinearAlgebra.TensorProduct.Intersection.Finite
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

/-- A witnessing cut persists under scalar extension whenever its kernel
inclusion remains injective after tensoring. -/
theorem hasDiagonalIndex_baseChange_of_injective {n r : ℕ}
    (hr : HasDiagonalRank (fun i ↦ F i (-(n : ℤ))) r)
    (he : (r : ℤ) = e + n * ∑ i, (d i : ℤ))
    (S : Type*) [CommRing S] [Algebra R S]
    (hi : Function.Injective ((⨅ i, F i (-(n : ℤ))).subtype.lTensor S)) :
    HasDiagonalIndex (fun i k ↦ (F i k).baseChange S) d e :=
  ⟨n, r, hr.baseChange_of_injective S hi, he⟩

/-- Flat principal parts at nonpositive cuts suffice for the index
condition to persist under arbitrary scalar extension. -/
theorem HasDiagonalIndex.baseChange (H : HasDiagonalIndex F d e)
    (hfl : ∀ i n, n ≤ 0 → Module.Flat R (M ⧸ F i n))
    (S : Type*) [CommRing S] [Algebra R S] :
    HasDiagonalIndex (fun i n ↦ (F i n).baseChange S) d e := by
  obtain ⟨n, r, hr, he⟩ := H
  have (i : ι) := hfl i (-(n : ℤ)) (by omega)
  exact hasDiagonalIndex_baseChange_of_injective hr he S
    ((isPure_iInf_of_surjective_pi_mkQ hr.surjective).lTensor_injective S)

/-- Over a field, the index condition is equivalent to finite kernel,
finite cokernel, and the prescribed linear index at cut zero. -/
theorem hasDiagonalIndex_iff_index_zero {K : Type u} [Field K] {V : Type*}
    [AddCommGroup V] [Module K V] {F : ι → ℤ → Submodule K V} {d : ι → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (F i)) (hex : ∀ i, ⨆ n, F i n = ⊤)
    (hf : ∀ i n, n < 0 → Module.Finite K ((F i n).Subquotient (F i (n + 1))))
    (hd : ∀ i n, n < 0 → Module.finrank K ((F i n).Subquotient (F i (n + 1))) = d i) :
    HasDiagonalIndex F d e ↔
      Module.Finite K (intersectionStep F 0) ∧
      Module.Finite K ((∀ i, V ⧸ F i 0) ⧸ LinearMap.range (filtrationDiagonal F 0)) ∧
      (filtrationDiagonal F 0).index = e := by
  have h0 := index_filtrationDiagonal_iff ha hex (0 : ι → ℤ) (d := d) (e := e) hf hd
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero] at h0
  rw [h0, hasDiagonalIndex_iff]
  refine exists_congr fun n ↦ ?_
  have hle : (fun _ : ι ↦ -(n : ℤ)) ≤ (0 : ι → ℤ) :=
    fun _ ↦ neg_nonpos.mpr (Int.natCast_nonneg n)
  rw [and_iff_right hle]
  simp only [hasDiagonalRank_iff_finrank, filtrationDiagonal_def]
  rw [intersectionStep_def F (fun _ ↦ -(n : ℤ))]
  exact ⟨fun ⟨r, ⟨hs, hfin, hfr⟩, he⟩ ↦ ⟨hs, hfin, hfr ▸ he⟩,
    fun ⟨hs, hfin, he⟩ ↦ ⟨_, ⟨hs, hfin, rfl⟩, he⟩⟩

end Submodule
