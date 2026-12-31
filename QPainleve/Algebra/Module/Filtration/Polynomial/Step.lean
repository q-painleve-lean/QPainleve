/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.Algebra.Module.LocalizedModule.Basic
import TauCeti.Algebra.Algebra.Subalgebra.Lattice
import QPainleve.Algebra.Module.Filtration.Localization
import TauCeti.Algebra.Module.Submodule.Pointwise
import TauCeti.Algebra.Group.Action.Pow

/-! # The polynomial lattice on the positive rows of a shift -/

public section

open scoped Pointwise
open Polynomial

namespace Submodule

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

/-- The coordinate takes each positive step onto the step one weight higher. -/
theorem X_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) :
    z • positiveStep ha hs i n = positiveStep ha hs i (n + b i) := by
  have he : positiveStep ha hs i n =
      (positiveStep ha hs i (n + b i)).comap (LinearMap.lsmul R[X] M z) := by
    ext x
    simp only [mem_comap, mem_positiveStep, LinearMap.lsmul_apply, hs i i.prop]
  rw [← map_lsmul_eq_smul, he, map_comap_eq_of_surjective (show Function.Surjective
    (LinearMap.lsmul R[X] M z) from hz)]

/-- Multiplication by a power of the variable advances the row by the
corresponding multiple of its own weight. -/
theorem X_pow_smul_positiveStep (hz : Function.Surjective fun x : M ↦ z • x)
    (i : Pos) (n : ℤ) (k : ℕ) :
    z ^ k • positiveStep ha hs i n = positiveStep ha hs i (n + k • b i) :=
  TauCeti.pow_smul_eq_add_nsmul (X_smul_positiveStep ha hs hz i) k n

/-- After inverting the variable the simultaneous positive lattice is the
whole ambient module. No finiteness of the individual steps is needed. -/
theorem isLocalizedModule_iInf_positiveStep [Finite Pos]
    (hz : Function.Bijective fun x : M ↦ z • x)
    (hex : ∀ i : Pos, ⨆ n, F i n = ⊤) (c : Pos → ℤ) :
    IsLocalizedModule (Submonoid.powers z) (⨅ i, positiveStep ha hs i (c i)).subtype := by
  apply IsLocalizedModule.iInf_of_positive_shift (P := positiveStep ha hs) hz _ _ _ c
  · intro i a d h x hx
    exact (mem_positiveStep ha hs).mpr (ha i i.prop h ((mem_positiveStep ha hs).mp hx))
  · intro i
    apply Submodule.restrictScalars_injective R
    rw [restrictScalars_iSup, restrictScalars_top]
    simpa only [restrictScalars_positiveStep] using hex i
  · intro i n x hx
    apply (mem_positiveStep ha hs).mpr
    apply ha i i.prop (add_le_add_right (show 1 ≤ b i by exact i.prop) n)
    exact (hs i i.prop n x).mpr ((mem_positiveStep ha hs).mp hx)

end Submodule
