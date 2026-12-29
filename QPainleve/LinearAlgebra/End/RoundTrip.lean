/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Index
public import Mathlib.LinearAlgebra.Eigenspace.Zero
import TauCeti.LinearAlgebra.Charpoly.Comp
import TauCeti.LinearAlgebra.Eigenspace.Range

/-!
# Generalized eigenspaces along a chain of factorizations

A pair of opposite arrows whose two round trips equal the vertex operators
minus the same scalar preserves generalized multiplicities away from that
scalar. At the scalar itself, the jump is the index of the forward map.
No splitting hypothesis on the characteristic polynomials is required.
-/

public section

open Module Polynomial

namespace LinearMap

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

private theorem rootMultiplicity_X_pow_ite [DecidableEq K] (a b : K) (n : ℕ) :
    rootMultiplicity (a - b) (X ^ n) = if a = b then n else 0 := by
  split
  · next h =>
      rw [h, sub_self]
      simpa using rootMultiplicity_X_sub_C_pow (0 : K) n
  · next h =>
      exact rootMultiplicity_eq_zero (by simp [IsRoot.def, pow_ne_zero _ (sub_ne_zero.mpr h)])

private theorem genEigenspace_shift (A : End K M) (a b : K) (k : ℕ∞) :
    A.genEigenspace b k = (A - a • 1).genEigenspace (b - a) k := by
  ext x
  rw [End.mem_genEigenspace, End.mem_genEigenspace, sub_smul, sub_sub_eq_add_sub, sub_add_cancel]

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
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ X_ne_zero) (charpoly_monic _).ne_zero),
    rootMultiplicity_X_pow_ite, rootMultiplicity_X_pow_ite, ← finrank_maxGenEigenspace_eq,
    ← finrank_maxGenEigenspace_eq, hM, hN, End.maxGenEigenspace, End.maxGenEigenspace] at he
  rw [index_eq_of_finiteDimensional, End.maxGenEigenspace, End.maxGenEigenspace,
    genEigenspace_shift A a, genEigenspace_shift B a]
  by_cases h : b = a <;> simp [h] at he ⊢ <;> omega

/-- Away from the edge label the forward arrow itself is a bijection on
generalized eigenspaces of every order, even in infinite dimension. -/
theorem bijOn_genEigenspace_of_roundTrips
    {A : End K M} {B : End K N} (f : M →ₗ[K] N) (g : N →ₗ[K] M) {a b : K}
    (hM : g ∘ₗ f = A - a • 1) (hN : f ∘ₗ g = B - a • 1) (hne : b ≠ a) (k : ℕ∞) :
    Set.BijOn f (A.genEigenspace b k) (B.genEigenspace b k) := by
  have hd : Disjoint (A.genEigenspace b k) (ker f) := by
    refine (A.disjoint_genEigenspace hne k 1).mono_right ?_
    rw [End.genEigenspace_one, ← hM]
    exact ker_le_ker_comp f g
  have hi := disjoint_ker_iff_injOn.mp hd
  rw [genEigenspace_shift A a, ← hM] at hi ⊢
  rw [genEigenspace_shift B a, ← hN]
  refine ⟨End.mapsTo_genEigenspace_of_comp f (comp_assoc f g f) (b - a) k, hi, ?_⟩
  intro y hy
  obtain ⟨z, hz, he⟩ := End.surjOn_pow_genEigenspace_of_isUnit
    (f := f ∘ₗ g) (sub_ne_zero.mpr hne).isUnit k 1 hy
  exact ⟨g z, End.mapsTo_genEigenspace_of_comp g (comp_assoc g f g) (b - a) k hz,
    by simpa using he⟩

end LinearMap
