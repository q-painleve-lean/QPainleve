/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow

/-! # The polynomial lattice on the positive rows of a shift -/

public section

open scoped Pointwise
open Polynomial

open Submodule

namespace QPainleve

/-- The linear equivalence given by multiplication by `X` carries each
filtration step onto the step shifted by its row weight. -/
theorem map_lsmul_X_eq_add {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (hs : ∀ i n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)
    (hz : Function.Bijective fun x : M ↦ (X : R[X]) • x) (i : ι) (n : ℤ) :
    (F i n).map (LinearEquiv.ofBijective
      ((LinearMap.lsmul R[X] M X).restrictScalars R) hz).toLinearMap = F i (n + b i) :=
  map_equiv_eq_iff.mpr (hs i n)

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

/-- At a positive row the given polynomial action preserves every step. -/
def positiveStep (i : Pos) (n : ℤ) : Submodule R[X] M where
  __ := (F i n).toAddSubmonoid
  smul_mem' f x hx :=
    (F i n).smul_mem_of_mem_adjoin (s := {z}) (by
      simp only [Set.mem_singleton_iff, forall_eq]
      exact fun y hy ↦ ha i i.prop (le_add_of_nonneg_right i.prop.le)
        ((hs i i.prop n y).mpr hy))
      (by rw [Polynomial.adjoin_X]; exact Algebra.mem_top) hx

@[simp]
theorem mem_positiveStep {i : Pos} {n : ℤ} {x : M} :
    x ∈ positiveStep ha hs i n ↔ x ∈ F i n := by rfl

@[simp]
theorem restrictScalars_positiveStep (i : Pos) (n : ℤ) :
    (positiveStep ha hs i n).restrictScalars R = F i n := by rfl

/-- The polynomial steps decrease as the cut increases. -/
theorem antitone_positiveStep (i : Pos) : Antitone (positiveStep ha hs i) :=
  fun _ _ h ↦ ha i i.prop h

/-- Passing to polynomial steps preserves and reflects exhaustivity. -/
@[simp] theorem iSup_positiveStep_eq_top_iff (i : Pos) :
    (⨆ n, positiveStep ha hs i n) = ⊤ ↔ (⨆ n, F i n) = ⊤ := by
  rw [← restrictScalars_eq_top_iff R, restrictScalars_iSup]
  rfl

/-- Pulling a shifted positive step back along the coordinate recovers the original step. -/
@[simp] theorem comap_lsmul_X_positiveStep (i : Pos) (n : ℤ) :
    (positiveStep ha hs i (n + b i)).comap (LinearMap.lsmul R[X] M z) =
      positiveStep ha hs i n := by
  ext x
  simp only [mem_comap, mem_positiveStep, LinearMap.lsmul_apply, hs i i.prop]

/-- The coordinate takes each positive step onto the step one weight higher. -/
theorem X_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) :
    z • positiveStep ha hs i n = positiveStep ha hs i (n + b i) := by
  rw [← map_lsmul_eq_smul, ← comap_lsmul_X_positiveStep ha hs i n,
    map_comap_eq_of_surjective (show Function.Surjective
    (LinearMap.lsmul R[X] M z) from hz)]

/-- Multiplication by a power of the variable advances the row by the
corresponding multiple of its own weight. -/
theorem X_pow_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) :
    z ^ k • positiveStep ha hs i n = positiveStep ha hs i (n + k • b i) :=
  TauCeti.pow_smul_eq_add_nsmul (X_smul_positiveStep ha hs hz i) k n

end QPainleve
