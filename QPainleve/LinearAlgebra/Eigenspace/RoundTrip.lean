/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import QPainleve.LinearAlgebra.Eigenspace.Shift
import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Eigenspace.Range

/-!
# Generalized eigenspaces along a chain of factorizations

A pair of opposite arrows whose two round trips equal the vertex operators
minus the same scalar preserves generalized eigenspaces whenever the
difference from this scalar is a unit. At the scalar itself, the jump is the index
of the forward map.
No splitting hypothesis on the characteristic polynomials is required.
-/

public section

open Module Polynomial

namespace LinearMap

/-- Each arrow intertwines the two operators when the round trips factor
their shifts by the same scalar. This also applies at the shifting eigenvalue. -/
theorem comp_eq_of_roundTrips
    {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    (f : M →ₗ[K] N) (g : N →ₗ[K] M) {A : End K M} {B : End K N} {a : K}
    (hM : g ∘ₗ f = A - a • 1) (hN : f ∘ₗ g = B - a • 1) :
    B ∘ₗ f = f ∘ₗ A := by
  rw [← sub_add_cancel B (a • 1), ← sub_add_cancel A (a • 1), ← hN, ← hM]
  ext x
  simp

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

/-- For opposite arrows factoring the two shifts by the same scalar, the
index measures the jump of generalized multiplicity at that scalar.
Every other generalized multiplicity is unchanged. -/
theorem sub_finrank_maxGenEigenspace_of_roundTrips [Module.Finite K M] [Module.Finite K N]
    [DecidableEq K] {A : End K M} {B : End K N} (f : M →ₗ[K] N) (g : N →ₗ[K] M) {a : K}
    (hM : g ∘ₗ f = A - a • 1) (hN : f ∘ₗ g = B - a • 1) (b : K) :
    (finrank K (A.maxGenEigenspace b) : ℤ) - finrank K (B.maxGenEigenspace b) =
      if b = a then f.index else 0 := by
  have he := congrArg (rootMultiplicity (b - a)) (X_pow_finrank_mul_charpoly_comp_comm f g)
  rw [rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero)] at he
  simp only [← count_roots, roots_X_pow, Multiset.count_nsmul, Multiset.count_singleton,
    mul_ite, mul_one, mul_zero] at he
  rw [count_roots, count_roots, ← finrank_maxGenEigenspace_eq,
    ← finrank_maxGenEigenspace_eq, hM, hN, End.maxGenEigenspace, End.maxGenEigenspace] at he
  rw [End.genEigenspace_sub_smul_id, End.genEigenspace_sub_smul_id, sub_add_cancel] at he
  rw [index_eq_of_finiteDimensional, End.maxGenEigenspace, End.maxGenEigenspace]
  by_cases h : b = a <;> simp [sub_eq_zero, h] at he ⊢ <;> omega

/-- If the difference from the edge label is a unit, the forward arrow
is a bijection on generalized eigenspaces of every order over any commutative ring. -/
theorem bijOn_genEigenspace_of_roundTrips
    {K M N : Type*} [CommRing K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {A : End K M} {B : End K N} (f : M →ₗ[K] N) (g : N →ₗ[K] M) {a b : K}
    (hM : g ∘ₗ f = A - a • 1) (hN : f ∘ₗ g = B - a • 1) (hu : IsUnit (b - a)) (k : ℕ∞) :
    Set.BijOn f (A.genEigenspace b k) (B.genEigenspace b k) := by
  have hd : Disjoint (A.genEigenspace b k) (ker f) := by
    refine (A.disjoint_genEigenspace_of_isUnit_sub hu k 1).mono_right ?_
    rw [End.genEigenspace_one, ← hM]
    exact ker_le_ker_comp f g
  have hi := disjoint_ker_iff_injOn.mp hd
  refine ⟨End.mapsTo_genEigenspace_of_comp f (f.comp_eq_of_roundTrips g hM hN) b k, hi, ?_⟩
  have hB : B.genEigenspace b k = End.genEigenspace (f ∘ₗ g) (b - a) k := by simp [hN]
  intro y hy
  rw [hB] at hy
  obtain ⟨z, hz, he⟩ := End.surjOn_pow_genEigenspace_of_isUnit
    (f := f ∘ₗ g) hu k 1 hy
  rw [← hB] at hz
  exact ⟨g z, End.mapsTo_genEigenspace_of_comp g (g.comp_eq_of_roundTrips f hN hM) b k hz,
    by simpa using he⟩

end LinearMap
