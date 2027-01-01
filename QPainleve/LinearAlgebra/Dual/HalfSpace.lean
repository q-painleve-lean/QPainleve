/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.Algebra.Module.Primitive.Basic
import TauCeti.LinearAlgebra.LinearMap.Avoidance

/-!
# Ordering primitive vectors in a half-space

A generic integral form separates the finitely many points obtained by normalizing
primitive vectors to height one. Clearing denominators gives integral forms
vanishing on each vector with opposite signs on its two sides.
-/

public section

namespace Module.Dual

/-- Over an infinite domain a single functional can be chosen nonzero
on any finite family of nonzero vectors in a projective module. -/
theorem exists_forall_apply_ne_zero_of_projective (R : Type*) [CommRing R] [IsDomain R]
    [Infinite R] {ι M : Type*} [Finite ι] [AddCommGroup M] [Module R M] [Module.Projective R M]
    {v : ι → M} (hv : ∀ i, v i ≠ 0) :
    ∃ x : Module.Dual R M, ∀ i, x (v i) ≠ 0 := by
  exact LinearMap.exists_forall_apply_ne (fun i ↦ Dual.eval R M (v i)) (fun _ ↦ 0)
    (fun i ↦ Module.Projective.exists_dual_ne_zero R (hv i))

variable {ι N : Type*} [AddCommGroup N] [Module.Projective ℤ N] {v : ι → N}

/-- Order distinct primitive vectors of positive height by rational slope.
Each has an integral tangent form positive on all earlier vectors and
negative on all later ones. -/
theorem exists_slope_tangent (s : Finset ι) (hinj : Set.InjOn v s)
    (hprim : ∀ i ∈ s, ∃ d : Module.Dual ℤ N, d (v i) = 1)
    (x : Module.Dual ℤ N) (hx : ∀ i ∈ s, 0 < x (v i)) :
    ∃ r : ι → ℚ, ∀ i ∈ s, ∃ m : Module.Dual ℤ N, m (v i) = 0 ∧
      ∀ j ∈ s, j ≠ i → (r j ≤ r i → 0 < m (v j)) ∧ (r i ≤ r j → m (v j) < 0) := by
  let w (p : {p : s × s // p.2 ≠ p.1}) :=
    x (v p.val.2) • v p.val.1 - x (v p.val.1) • v p.val.2
  have hw : ∀ p, w p ≠ 0 := by
    rintro ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩, hji⟩ he
    have h : x (v j) • v i = x (v i) • v j := sub_eq_zero.mp he
    let : HasUniqueDiv N := .of_isTorsionFree ℤ N
    apply hji
    apply Subtype.ext
    apply hinj hj hi
    exact TauCeti.IsPrimitive.eq_of_pos_zsmul_eq (TauCeti.isPrimitive_def.mpr (hprim j hj))
      (TauCeti.isPrimitive_def.mpr (hprim i hi))
      (hx i hi) (hx j hj) h.symm
  obtain ⟨y, hy⟩ := exists_forall_apply_ne_zero_of_projective ℤ hw
  refine ⟨fun i ↦ (y (v i) : ℚ) / x (v i), fun i hi ↦
    ⟨y (v i) • x - x (v i) • y, by simp [mul_comm], ?_⟩⟩
  intro j hj hji
  have hi' : (0 : ℚ) < x (v i) := by exact_mod_cast hx i hi
  have hj' : (0 : ℚ) < x (v j) := by exact_mod_cast hx j hj
  have hne := hy ⟨(⟨i, hi⟩, ⟨j, hj⟩), fun he ↦ hji (congrArg Subtype.val he)⟩
  simp only [w, map_sub, map_smul, smul_eq_mul, sub_ne_zero] at hne
  have hn : y (v i) * x (v j) ≠ y (v j) * x (v i) := by simpa [mul_comm] using hne
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_pos, sub_neg]
  rw [mul_comm (x (v i))]
  constructor
  · intro hle
    exact lt_of_le_of_ne (by exact_mod_cast (div_le_div_iff₀ hj' hi').mp hle) hn.symm
  · intro hle
    exact lt_of_le_of_ne (by exact_mod_cast (div_le_div_iff₀ hi' hj').mp hle) hn

/-- Among at least two distinct primitive vectors in a common open half-space,
one can expose a ray other than a prescribed ray by an integral form. -/
theorem exists_exposed_ne (s : Finset ι) (hinj : Set.InjOn v s)
    (hprim : ∀ i ∈ s, ∃ d : Module.Dual ℤ N, d (v i) = 1)
    (x : Module.Dual ℤ N) (hx : ∀ i ∈ s, 0 < x (v i))
    {i : ι} (hi : i ∈ s) (hne : ∃ j ∈ s, j ≠ i) :
    ∃ j ∈ s, j ≠ i ∧ ∃ m : Module.Dual ℤ N,
      m (v j) = 0 ∧ ∀ k ∈ s, k ≠ j → 0 < m (v k) := by
  obtain ⟨r, hr⟩ := exists_slope_tangent s hinj hprim x hx
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image s r ⟨i, hi⟩
  obtain ⟨b, hb, hmin⟩ := Finset.exists_min_image s r ⟨i, hi⟩
  by_cases hai : a = i
  · subst a
    obtain ⟨m, hm, ht⟩ := hr b hb
    have hbi : b ≠ i := by
      rintro rfl
      obtain ⟨k, hk, hkb⟩ := hne
      exact (ht k hk hkb).1 (hmax k hk) |>.not_ge ((ht k hk hkb).2 (hmin k hk)).le
    refine ⟨b, hb, hbi, -m, by simp [hm], fun k hk hkb ↦ ?_⟩
    simpa using (ht k hk hkb).2 (hmin k hk)
  · obtain ⟨m, hm, ht⟩ := hr a ha
    exact ⟨a, ha, hai, m, hm, fun k hk hka ↦ (ht k hk hka).1 (hmax k hk)⟩

end Module.Dual
