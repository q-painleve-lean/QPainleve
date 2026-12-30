/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Coefficients.Detection
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Semisimple
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.Euler.Basic
import QPainleve.LinearAlgebra.Dual.Finite
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Perfection and Euler characteristic of the coefficient complex -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open TauCeti.DerivedDeRham
open DerivedCategory

universe u v w

namespace CategoryTheory

section

variable (k : Type u) [CommRing k] [IsSemisimpleRing k]
    {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (E : C) (d : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]

local notation "V" => coevaluationCoefficients k E d

variable (X : C)

/-- A finite family of finite-dimensional spaces of maps to shifts is
necessary and sufficient for perfect coefficients. -/
theorem isPerfect_coevaluationCoefficients_iff :
    IsPerfect k ((V).obj X) ↔
      (∀ n : ℤ, Module.Finite k (X ⟶ E⟦n⟧)) ∧ {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)}.Finite := by
  have (n : ℤ) : Module.Projective k (X ⟶ E⟦n⟧) := Module.projective_of_isSemisimpleRing k _
  let e := Equiv.subLeft d
  let S := {n : ℤ | Nontrivial (X ⟶ E⟦n⟧)}
  have hs : {i : ℤ | ¬ IsZero ((homologyFunctor _ i).obj ((V).obj X))} = e ⁻¹' S := by
    ext i
    change ¬ IsZero _ ↔ Nontrivial (X ⟶ E⟦d - i⟧)
    rw [isZero_homology_coevaluationCoefficients_iff, not_subsingleton_iff_nontrivial]
  rw [isPerfect_iff_of_isSemisimpleRing, hs]
  apply and_congr
  · rw [e.surjective.forall (p := fun n ↦ Module.Finite k (X ⟶ E⟦n⟧))]
    exact forall_congr' fun i ↦
      (Module.Finite.equiv_iff (coevaluationCoefficientsHomologyIso k E d X i).toLinearEquiv).trans
        (Module.finite_dual_iff_of_projective k)
  · exact ⟨fun h ↦ by simpa [e.image_preimage] using h.image e,
      fun h ↦ h.preimage e.injective.injOn⟩

end

variable (k : Type u) [Field k] {C : Type*} [Category.{v} C] [Preadditive C] [Linear k C]
    [HasShift C ℤ] (E : C) (d : ℤ)
    [HasDerivedCategory.{w} (ModuleCat.{max u v} k)]

local notation "V" => coevaluationCoefficients k E d

variable (X : C)

/-- Dualization reverses degrees and the shift contributes the parity of d.
For a surface the sign is positive. -/
theorem homologyEulerChar_coevaluationCoefficients :
    homologyEulerChar ((V).obj X) =
      (d.negOnePow : ℤ) * ∑ᶠ n : ℤ, (n.negOnePow : ℤ) * Module.finrank k (X ⟶ E⟦n⟧) := by
  let f (i : ℤ) := (i.negOnePow : ℤ) *
    Module.finrank k ((homologyFunctor (ModuleCat.{max u v} k) i).obj ((V).obj X))
  rw [homologyEulerChar_def]
  change (∑ᶠ i, f i) = _
  rw [← finsum_comp_equiv (Equiv.subLeft d) (f := f), mul_finsum]
  refine finsum_congr fun n ↦ ?_
  have h := (coevaluationCoefficientsHomologyIso k E d X (d - n)).toLinearEquiv.finrank_eq
  change _ = Module.finrank k (Module.Dual k (X ⟶ E⟦d - (d - n)⟧)) at h
  simp only [Subspace.dual_finrank_eq] at h
  have hn : d - (d - n) = n := by lia
  rw [hn] at h
  simp only [f, Equiv.subLeft_apply, Int.negOnePow_sub, Units.val_mul, h, mul_assoc]

/-- A one-dimensional top Ext group with all other degrees zero contributes
one to the Euler characteristic after the compensating shift. -/
theorem homologyEulerChar_coevaluationCoefficients_eq_one
    (hz : ∀ n : ℤ, n ≠ d → Subsingleton (X ⟶ E⟦n⟧))
    (hr : Module.finrank k (X ⟶ E⟦d⟧) = 1) :
    homologyEulerChar ((V).obj X) = 1 := by
  rw [homologyEulerChar_coevaluationCoefficients]
  have h (n : ℤ) (hn : n ≠ d) :
      (n.negOnePow : ℤ) * Module.finrank k (X ⟶ E⟦n⟧) = 0 := by
    have := hz n hn
    simp [Module.finrank_zero_of_subsingleton]
  rw [finsum_eq_single _ d h, hr]
  simp [← Units.val_mul, Int.units_mul_self]

end CategoryTheory
