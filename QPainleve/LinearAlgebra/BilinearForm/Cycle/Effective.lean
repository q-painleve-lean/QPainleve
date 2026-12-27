/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import TauCeti.Data.ZMod.Induction
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Effective representatives of degree one along a connected cycle

The indices of an effective sum need not be distinct prime classes.
Connectedness rules out any residual summands, including repetitions,
without assuming linear independence of the boundary classes.
-/

public section

open Finset

namespace LinearMap.BilinForm

variable {M ι : Type*} [AddCommGroup M] {B : LinearMap.BilinForm ℤ M}
  {n : ℕ} [NeZero n] {D : ZMod n → M} {s : Finset ι} {p : ι → M}

private theorem empty_of_boundary_sum (hs : B.IsSymm)
    (edge : ∀ i, D i ≠ D (i + 1) → 0 < B (D i) (D (i + 1)))
    (hoff : ∀ i j, D i ≠ D j → 0 ≤ B (D i) (D j))
    (hmem : ∀ i ∈ s, p i ∈ Set.range D)
    {e : M} (he : B e (∑ i, D i) = 1)
    (hz : B (∑ j ∈ s, p j) (∑ i, D i) = 0)
    (he0 : ∀ j ∈ s, B e (p j) = 0)
    (hz0 : ∀ j ∈ s, B (∑ k ∈ s, p k) (p j) = 0) : s = ∅ := by
  let A := {i | D i ∈ p '' (s : Set ι)}
  have outside (i) (hi : i ∉ A) (j) (hj : j ∈ s) : 0 ≤ B (D i) (p j) := by
    obtain ⟨k, hk⟩ := hmem j hj
    rw [← hk]
    exact hoff i k fun h ↦ hi ⟨j, hj, hk.symm.trans h.symm⟩
  have hn (i) : 0 ≤ B (∑ j ∈ s, p j) (D i) := by
    by_cases hi : i ∈ A
    · obtain ⟨j, hj, h⟩ := hi
      rw [← h, hz0 j hj]
    rw [hs.eq, map_sum]
    exact sum_nonneg (outside i hi)
  rw [map_sum] at hz
  have hall := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hn i).mp hz
  by_contra hne
  obtain ⟨j, hj⟩ := ne_empty_iff_nonempty.mp hne
  obtain ⟨i, hi⟩ := hmem j hj
  have ha : A.Nonempty := ⟨i, j, hj, hi.symm⟩
  have hfull : A = Set.univ := by
    apply ZMod.eq_univ_of_forall_add_one_mem ha
    intro k hk
    by_contra hout
    have h := hall (k + 1) (mem_univ _)
    rw [hs.eq, map_sum] at h
    obtain ⟨l, hl, hkl⟩ := hk
    have heq := (sum_eq_zero_iff_of_nonneg (outside _ hout)).mp h l hl
    rw [hkl, hs.eq] at heq
    exact (edge k (fun h ↦ hout ⟨l, hl, hkl.trans h⟩)).ne' heq
  rw [map_sum] at he
  suffices (∑ i, B e (D i)) = 0 by omega
  apply sum_eq_zero
  intro k _
  obtain ⟨l, hl, hkl⟩ := (show k ∈ A by rw [hfull]; trivial)
  rw [← hkl, he0 l hl]

/-- A class of degree one and square minus one that meets the boundary
nonnegatively cannot carry any effective boundary summands after extracting
a degree-one component satisfying the adjunction bound. -/
theorem IsSymm.eq_empty_of_effective_boundary (hs : B.IsSymm)
    (edge : ∀ i, D i ≠ D (i + 1) → 0 < B (D i) (D (i + 1)))
    (hoff : ∀ i j, D i ≠ D j → 0 ≤ B (D i) (D j))
    (hmem : ∀ i ∈ s, p i ∈ Set.range D)
    {e : M} (he : B e (∑ i, D i) = 1) (hadj : -1 ≤ B e e)
    (hen : ∀ i, 0 ≤ B e (D i))
    {x : M} (hx : x = e + ∑ j ∈ s, p j) (hdeg : B x (∑ i, D i) = 1)
    (hsq : B x x = -1) (hxn : ∀ i, 0 ≤ B x (D i)) : s = ∅ := by
  let z := ∑ j ∈ s, p j
  have hn {y : M} (hy : ∀ i, 0 ≤ B y (D i)) (j) (hj : j ∈ s) : 0 ≤ B y (p j) := by
    obtain ⟨i, hi⟩ := hmem j hj
    exact hi ▸ hy i
  have hez : 0 ≤ B e z := by unfold z; rw [map_sum]; exact sum_nonneg (hn hen)
  have hxz : 0 ≤ B x z := by unfold z; rw [map_sum]; exact sum_nonneg (hn hxn)
  change x = e + z at hx
  have hself : B x x = B e e + B e z + B x z := by
    conv => lhs; rhs; rw [hx]
    rw [map_add, hs.eq x e, hx, map_add]
  have hev : B e z = 0 := by omega
  have hxv : B x z = 0 := by omega
  have hz : B z (∑ i, D i) = 0 := by
    rw [hx, map_add, LinearMap.add_apply, he] at hdeg
    omega
  unfold z at hev hxv
  rw [map_sum] at hev hxv
  have he0 := (sum_eq_zero_iff_of_nonneg (hn hen)).mp hev
  have hx0 := (sum_eq_zero_iff_of_nonneg (hn hxn)).mp hxv
  apply empty_of_boundary_sum hs edge hoff hmem he hz he0
  intro j hj
  have h := hx0 j hj
  rw [hx, map_add, LinearMap.add_apply, he0 j hj, zero_add] at h
  exact h

/-- If every degree-zero summand is a boundary class and the degree-one
summands satisfy adjunction and meet the boundary nonnegatively, a boundary-nef
effective sum of degree one and square minus one consists of a single summand.
In particular its multiplicity is one. -/
theorem IsSymm.exists_singleton_of_degree_one (hs : B.IsSymm)
    (edge : ∀ i, D i ≠ D (i + 1) → 0 < B (D i) (D (i + 1)))
    (hoff : ∀ i j, D i ≠ D j → 0 ≤ B (D i) (D j))
    (hnef : ∀ j ∈ s, 0 ≤ B (p j) (∑ i, D i))
    (hzero : ∀ j ∈ s, B (p j) (∑ i, D i) = 0 → p j ∈ Set.range D)
    (hone : ∀ j ∈ s, B (p j) (∑ i, D i) = 1 →
      -1 ≤ B (p j) (p j) ∧ ∀ i, 0 ≤ B (p j) (D i))
    {x : M} (hx : x = ∑ j ∈ s, p j) (hdeg : B x (∑ i, D i) = 1)
    (hsq : B x x = -1) (hxn : ∀ i, 0 ≤ B x (D i)) :
    ∃ j, s = {j} ∧ x = p j := by
  classical
  have hsum := hdeg
  rw [hx, map_sum B, LinearMap.sum_apply] at hsum
  obtain ⟨j, hj, hjp⟩ : ∃ j ∈ s, B (p j) (∑ i, D i) ≠ 0 := by
    by_contra! h
    rw [sum_eq_zero h] at hsum
    contradiction
  rw [← add_sum_erase _ _ hj] at hsum
  have hn (l) (hl : l ∈ s.erase j) := hnef l (mem_of_mem_erase hl)
  have ht := sum_nonneg hn
  have hjn := hnef j hj
  have hj1 : B (p j) (∑ i, D i) = 1 := by omega
  have hmem (l) (hl : l ∈ s.erase j) : p l ∈ Set.range D :=
    hzero l (mem_of_mem_erase hl) ((sum_eq_zero_iff_of_nonneg hn).mp (by omega) l hl)
  obtain ⟨hadj, hen⟩ := hone j hj hj1
  have he := hs.eq_empty_of_effective_boundary edge hoff hmem hj1 hadj hen
    (hx.trans (add_sum_erase _ _ hj).symm) hdeg hsq hxn
  have heq : s = {j} := by rw [← insert_erase hj, he, insert_empty_eq]
  exact ⟨j, heq, by simpa only [heq, sum_singleton] using hx⟩

end LinearMap.BilinForm
