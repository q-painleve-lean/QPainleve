/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Polynomial.Step
public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

/-! # Interpolation with the opposite rows kept bounded -/

public noncomputable section

open scoped Pointwise
open Polynomial

open Submodule

namespace QPainleve

section

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R[X] M] [IsScalarTower R R[X] M]
    {F : ι → ℤ → Submodule R M} {b : ι → ℤ}
    (ha : ∀ i, 0 < b i → Antitone (F i))
    (hs : ∀ i, 0 < b i → ∀ n x, (X : R[X]) • x ∈ F i (n + b i) ↔ x ∈ F i n)

local notation "Pos" => {i // 0 < b i}

variable (c : ι → ℤ)

local notation "Nonpos" => {i // ¬0 < b i}
local notation "E" => (⨅ i : Pos, positiveStep ha hs i (c i))
local notation "V" => fun k : ℕ ↦ intersectionStep (fun i : Nonpos ↦ F i)
  ((fun i : Nonpos ↦ c i) + k • (fun i : Nonpos ↦ b i))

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

local notation "Nonpos" => {i // ¬0 < b i}
local notation "P" => fun i : Pos ↦ positiveStep ha hs i (c i)
local notation "V" => fun k : ℕ ↦ intersectionStep (fun i : Nonpos ↦ F i)
  ((fun i : Nonpos ↦ c i) + k • (fun i : Nonpos ↦ b i))

variable {d : ι → ℤ}
    (hd : ∀ i : {i // 0 < b i}, c i + b i ≤ d i)
    (hl : Function.Surjective (Subquotient.simultaneous (fun i ↦ F i (c i)) (fun i ↦ F i (d i))))

/-- A band on just the positive rows suffices to interpolate first jets. -/
theorem surjective_restriction_positiveStep_of_positive
    {a e : Pos → ℤ} (he : ∀ i : Pos, a i + b i ≤ e i)
    (h : Function.Surjective (Subquotient.simultaneous (fun i : Pos ↦ F i (a i))
      (fun i ↦ F i (e i)))) (hz : Function.Surjective fun x : M ↦ z • x) :
    Function.Surjective (Subquotient.restriction (fun i ↦ positiveStep ha hs i (a i))
      (fun i ↦ z • positiveStep ha hs i (a i))) := by
  rw [Subquotient.surjective_restriction_iff, Subquotient.surjective_simultaneous_iff_exists]
  intro y
  obtain ⟨x, hx, hxy⟩ := Subquotient.surjective_simultaneous_iff_exists.mp h
    (fun i ↦ ⟨(y i).val, (mem_positiveStep ha hs).mp (y i).prop⟩)
  refine ⟨x, (mem_iInf _).mpr fun i ↦ (mem_positiveStep ha hs).mpr ((mem_iInf _).mp hx i),
    fun i ↦ ?_⟩
  rw [X_smul_positiveStep ha hs hz, mem_positiveStep]
  exact ha i i.prop (he i) (hxy i)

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
  obtain ⟨x, hx, h⟩ := Subquotient.surjective_simultaneous_iff_exists.mp hl (fun i ↦ ⟨u i, hu i⟩)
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
  surjective_restriction_positiveStep_of_positive ha hs (a := fun i ↦ c i)
    (e := fun i ↦ d i) hd (Subquotient.surjective_simultaneous_subtype (fun i ↦ 0 < b i) hl) hz

end QPainleve
