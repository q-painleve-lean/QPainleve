/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Simultaneous.Transport
import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Bound

/-! # Interpolation with the opposite rows kept bounded -/

public noncomputable section

open scoped Pointwise
open Polynomial

namespace Submodule

section

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "Pos" => {i // 0 < b i}

variable (c : ι → ℤ)

local notation "Neg" => {i // ¬0 < b i}
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))
local notation "V" => fun k : ℕ ↦ intersectionStep (fun i : Neg ↦ F i)
  ((fun i : Neg ↦ c i) + k • (fun i : Neg ↦ b i))

/-- Imposing the opposite bounds inside the positive polynomial lattice
recovers the original simultaneous band as a module over the base. -/
def positiveStepBandEquiv :
    ↥(((V) 0).comap ((E).subtype.restrictScalars R)) ≃ₗ[R] ↥(intersectionStep F c) := by
  let L := (E).restrictScalars R
  have he : L ⊓ (V) 0 = intersectionStep F c := by
    simp only [L, restrictScalars_iInf, restrictScalars_positiveStep,
      zero_smul, add_zero, intersectionStep_def, iInf_subtype]
    exact (iInf_split (fun i ↦ F i (c i)) (fun i ↦ 0 < b i)).symm
  exact (submoduleOfEquivInf ((V) 0) L).trans (LinearEquiv.ofEq _ _ he)

@[simp]
theorem positiveStepBandEquiv_apply_val (x) :
    (positiveStepBandEquiv ha hs c x).val = x.val.val := by
  rfl

@[simp]
theorem positiveStepBandEquiv_symm_apply_val (y) :
    ((positiveStepBandEquiv ha hs c).symm y).val.val = y.val := by
  rfl

end

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "z" => (X : R[X])
local notation "Pos" => {i // 0 < b i}

variable {c : ι → ℤ}

local notation "Neg" => {i // ¬0 < b i}
local notation "P" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "V" => fun k : ℕ ↦ intersectionStep (fun i : Neg ↦ F i)
  ((fun i : Neg ↦ c i) + k • (fun i : Neg ↦ b i))

variable {d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))

include hd hl

/-- Only the positive widths need to cover a full step of the shift.
To lift first jets on those rows, prescribe zero on the opposite rows. -/
theorem exists_mem_opposite_sub_mem_X_smul (hz : Function.Surjective fun x : M ↦ z • x)
    (y : ∀ i, (P) i) :
    ∃ x ∈ (V) 0, ∀ i, x - (y i).val ∈ z • (P) i := by
  classical
  let u (i : ι) := if h : 0 < b i then (y ⟨i, h⟩).val else 0
  have hu (i : ι) : u i ∈ F i (c i) := by
    unfold u
    split
    · exact (mem_positiveStep ha hs).mp (y ⟨i, ‹_›⟩).prop
    · exact zero_mem _
  obtain ⟨x, hx, h⟩ := Subquotient.surjective_simultaneous_iff_exists.mp hl u hu
  refine ⟨x, ?_, fun i ↦ ?_⟩
  · simp only [zero_smul, add_zero, mem_intersectionStep]
    exact fun i ↦ (mem_iInf _).mp hx i
  · rw [X_smul_positiveStep ha hs hz, mem_positiveStep]
    apply ha i i.prop (hd i)
    simpa only [u, dite_eq_left i.prop] using h i

/-- The simultaneous jet map on the positive rows is surjective without
any further bound on the opposite rows. -/
theorem surjective_restriction_positiveStep (hz : Function.Surjective fun x : M ↦ z • x) :
    Function.Surjective (Subquotient.restriction (P) (fun i ↦ z • (P) i)) :=
  Function.Surjective.of_comp ((surjective_restriction_comp_subtype_iff (P) _
    ((V) 0) (fun _ ↦ smul_le_self_of_tower _ _)).mpr
      (exists_mem_opposite_sub_mem_X_smul ha hs hd hl hz))

end Submodule
