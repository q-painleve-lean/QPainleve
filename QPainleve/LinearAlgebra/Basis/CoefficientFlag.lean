/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.LinearAlgebra.Basis.Filtration
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.LinearIndependent.SpanEq

/-!
# Bases adapted to a sequence of coefficients

A finite-dimensional vector space admits a single basis in which its
`k`-th coefficient has no nonzero coordinates past position `k`.
-/

public section

open Finset Module

variable {V : Type*} [AddCommGroup V]

/-- Every sequence has a constant basis in which coordinate `i` vanishes
on the first `i` coefficients. Zeros and dependent coefficients are allowed. -/
theorem Module.Basis.exists_repr_eq_zero_of_lt (K : Type*) [DivisionRing K] [Module K V]
    [FiniteDimensional K V] (f : ℕ → V) :
    ∃ b : Basis (Fin (finrank K V)) K V, ∀ (i : Fin (finrank K V)) (k : ℕ),
      k < i.val → (b.repr (f k)) i = 0 := by
  classical
  let r := finrank K V
  let A (k : ℕ) := if k ≤ r then Submodule.span K (f '' (range k : Set ℕ)) else ⊤
  have hm : Monotone A := by
    intro i j hij
    unfold A
    split_ifs with h h' <;> try exact le_top
    · exact Submodule.span_mono (Set.image_mono (range_mono hij))
    · omega
  have hz : A 0 = ⊥ := by simp [A]
  have ht : A (r + 1) = ⊤ := by simp [A]
  obtain ⟨b, p, _, hp⟩ := TauCeti.exists_basis_level_of_monotone A hm hz _ ht
  let e := Tuple.sort p
  refine ⟨b.reindex e.symm, ?_⟩
  intro i k hk
  rw [Basis.repr_reindex_apply, Equiv.symm_symm]
  have hk' : k + 1 ≤ r := by have hi := i.isLt; unfold r; omega
  have he : A (k + 1) = Submodule.span K (f '' (range (k + 1) : Set ℕ)) :=
    ite_eq_left hk'
  have hmem : f k ∈ A (k + 1) := by
    rw [he]
    exact Submodule.subset_span (Set.mem_image_of_mem f (mem_range.mpr (by omega)))
  rw [hp] at hmem
  by_contra hn
  have hs : p (e i) ≤ k + 1 :=
    b.repr_support_subset_of_mem_span _ hmem (Finsupp.mem_support_iff.mpr hn)
  have hlo : i.val + 1 ≤ finrank K ↥(A (k + 1)) := by
    rw [hp, b.linearIndependent.finrank_span_image, Set.ncard_eq_toFinset_card']
    rw [← Fin.card_Iic]
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro j hj
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_coe]
    exact (Tuple.monotone_sort p (mem_Iic.mp hj)).trans hs
  have hhi : finrank K ↥(A (k + 1)) ≤ k + 1 := by
    rw [he]
    exact (finrank_span_le_card _).trans (by simpa only
      [Finset.toFinset_coe, Set.toFinset_image, card_range] using
        (Finset.card_image_le (s := range (k + 1)) (f := f)))
  omega
