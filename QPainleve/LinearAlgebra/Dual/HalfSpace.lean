/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Ordering primitive vectors in a half-space

A generic integral form separates the finitely many points obtained by normalizing
primitive vectors to height one. Clearing denominators gives integral forms
vanishing on each vector and positive on its predecessors.
-/

public section

namespace Module.Dual

/-- Over an infinite domain a single functional can be chosen nonzero
on any finite family of nonzero vectors in a projective module. -/
theorem exists_forall_apply_ne_zero_of_projective (R : Type*) [CommRing R] [IsDomain R]
    [Infinite R] {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M] [Module.Projective R M]
    {v : ι → M} (hv : ∀ i, v i ≠ 0) :
    ∃ x : Module.Dual R M, ∀ i, x (v i) ≠ 0 := by
  suffices ∀ s : Set ι, s.Finite → ∃ x : Module.Dual R M, ∀ i ∈ s, x (v i) ≠ 0 by
    simpa using this Set.univ Set.finite_univ
  intro s hs
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i s _ hs ih =>
    obtain ⟨x, hx⟩ := ih
    by_cases hi : x (v i) = 0
    · obtain ⟨y, hy⟩ := Module.Projective.exists_dual_ne_zero R (hv i)
      -- For each old vector at most one coefficient is forbidden.
      let bad (j : ι) := {n : R | y (v j) + n * x (v j) = 0}
      have hbad : (⋃ j ∈ s, bad j).Finite := by
        refine hs.biUnion fun j hj ↦ Set.Subsingleton.finite ?_
        intro a ha b hb
        exact mul_right_cancel₀ (hx j hj) (add_left_cancel
          (show y (v j) + a * x (v j) = y (v j) + b * x (v j) from ha.trans hb.symm))
      obtain ⟨n, hn⟩ := hbad.exists_notMem
      refine ⟨y + n • x, ?_⟩
      rintro j (rfl | hj)
      · simpa [hi] using hy
      · exact fun h ↦ hn (Set.mem_biUnion (t := bad) hj (by simpa [bad] using h))
    · exact ⟨x, Set.forall_mem_insert.mpr ⟨hi, hx⟩⟩

variable {ι N : Type*} [AddCommGroup N] [Module.Projective ℤ N] {v : ι → N}

/-- Order distinct primitive vectors of positive height by rational slope.
Each has an integral tangent form strictly positive on all earlier vectors. -/
theorem exists_slope_tangent (s : Finset ι) (hinj : Set.InjOn v s)
    (hprim : ∀ i ∈ s, ∃ d : Module.Dual ℤ N, d (v i) = 1)
    (x : Module.Dual ℤ N) (hx : ∀ i ∈ s, 0 < x (v i)) :
    ∃ r : ι → ℚ, ∀ i ∈ s, ∃ m : Module.Dual ℤ N, m (v i) = 0 ∧
      ∀ j ∈ s, j ≠ i → r j ≤ r i → 0 < m (v j) := by
  let w (p : {p : s × s // p.2 ≠ p.1}) :=
    x (v p.val.2) • v p.val.1 - x (v p.val.1) • v p.val.2
  have hw : ∀ p, w p ≠ 0 := by
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hji⟩ he
    have h : x (v j) • v i = x (v i) • v j := sub_eq_zero.mp he
    obtain ⟨di, hdi⟩ := hprim i hi
    obtain ⟨dj, hdj⟩ := hprim j hj
    have heq : x (v i) = x (v j) := by
      apply Int.dvd_antisymm (hx i hi).le (hx j hj).le
      · exact ⟨di (v j), by simpa [hdi] using congrArg di h⟩
      · exact ⟨dj (v i), by simpa [hdj] using congrArg dj h.symm⟩
    rw [heq] at h
    apply hji
    apply Subtype.ext
    apply hinj hj hi
    by_contra hne
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr hne)
    exact hd (by
      rw [map_sub, sub_eq_zero]
      exact mul_left_cancel₀ (hx j hj).ne' (by simpa using congrArg d h.symm))
  obtain ⟨y, hy⟩ := exists_forall_apply_ne_zero_of_projective ℤ hw
  refine ⟨fun i ↦ (y (v i) : ℚ) / x (v i), fun i hi ↦
    ⟨y (v i) • x - x (v i) • y, by simp [mul_comm], ?_⟩⟩
  intro j hj hji hr
  have hle : y (v j) * x (v i) ≤ y (v i) * x (v j) := by
    have hi' : (0 : ℚ) < x (v i) := by exact_mod_cast hx i hi
    have hj' : (0 : ℚ) < x (v j) := by exact_mod_cast hx j hj
    exact_mod_cast (div_le_div_iff₀ hj' hi').mp hr
  have hne := hy ⟨(⟨i, hi⟩, ⟨j, hj⟩), fun he ↦ hji (congrArg Subtype.val he)⟩
  simp only [w, map_sub, map_smul, smul_eq_mul, sub_ne_zero] at hne
  simpa [mul_comm] using sub_pos.mpr (hle.lt_of_ne (by simpa [mul_comm] using hne.symm))

end Module.Dual
