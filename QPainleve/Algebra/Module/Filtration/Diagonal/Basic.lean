/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic
import QPainleve.LinearAlgebra.Pi.Subtype

/-! # The diagonal for simultaneous filtration bounds -/

public section

namespace Submodule

open LinearMap

section

variable {ι K M : Type*} [Ring K] [AddCommGroup M] [Module K M]
    (F : ι → ℤ → Submodule K M)

/-- The diagonal into the product of the quotients by the specified steps. -/
noncomputable def filtrationDiagonal (c : ι → ℤ) : M →ₗ[K] ∀ i, M ⧸ F i (c i) :=
  LinearMap.pi fun i ↦ (F i (c i)).mkQ

theorem filtrationDiagonal_def (c : ι → ℤ) :
    filtrationDiagonal F c = LinearMap.pi fun i ↦ (F i (c i)).mkQ := by rfl

@[simp] theorem filtrationDiagonal_apply (c : ι → ℤ) (x : M) (i : ι) :
    filtrationDiagonal F c x i = Quotient.mk x := by rfl

/-- A simultaneous lift restricts to any subfamily of the filtration. -/
theorem surjective_filtrationDiagonal_subtype {c : ι → ℤ}
    (h : Function.Surjective (filtrationDiagonal F c)) (p : ι → Prop) :
    Function.Surjective (filtrationDiagonal (fun i : Subtype p ↦ F i) (fun i ↦ c i)) := by
  classical
  rw [filtrationDiagonal_def] at h ⊢
  exact ((LinearMap.surjective_pi_iff_subtype _ p).mp h).1

@[simp] theorem ker_filtrationDiagonal (c : ι → ℤ) :
    ker (filtrationDiagonal F c) = intersectionStep F c := by
  rw [filtrationDiagonal, ker_pi, intersectionStep_def]
  exact iInf_congr fun _ ↦ ker_mkQ _

@[simp] theorem piMap_factor_comp_filtrationDiagonal (ha : ∀ i, Antitone (F i))
    {l c : ι → ℤ} (h : l ≤ c) :
    (LinearMap.piMap fun i ↦ factor (ha i (h i))) ∘ₗ filtrationDiagonal F c =
      filtrationDiagonal F l := by
  rw [filtrationDiagonal_def, filtrationDiagonal_def]
  exact Subquotient.piMap_factor_comp_pi_mkQ _ _ (fun i ↦ ha i (h i))

/-- A surjective diagonal at any common refinement gives independent lifts
without finiteness or global monotonicity. -/
theorem independentLifts_of_surjective_filtrationDiagonal
    {F : ι → ℤ → Submodule K M} {c l d : ι → ℤ}
    (he : ∀ i, F i (d i) ≤ F i (c i) ⊓ F i (l i))
    (hs : Function.Surjective (filtrationDiagonal F d)) :
    Subquotient.IndependentLifts (fun i ↦ F i (c i)) (fun i ↦ F i (l i)) := by
  rw [filtrationDiagonal_def] at hs
  exact (Subquotient.independentLifts_of_surjective_pi_mkQ (fun i ↦ F i (c i))
    (fun i ↦ F i (d i)) (fun i ↦ (he i).trans inf_le_left) hs).mono
    fun i ↦ (he i).trans inf_le_right

/-- A simultaneous lift at a refinement gives representatives in the
original cut for every class in the interval on a single row. -/
theorem intersectionStep_sup_eq_of_surjective_filtrationDiagonal
    {P : ι → ℤ → Submodule K M} {c d : ι → ℤ}
    (ha : ∀ i, P i (d i) ≤ P i (c i)) (hl : Function.Surjective (filtrationDiagonal P d))
    (i : ι) : intersectionStep P c ⊔ P i (d i) = P i (c i) := by
  rw [filtrationDiagonal_def] at hl
  have he := Subquotient.independentLifts_of_surjective_pi_mkQ
    (fun j ↦ P j (c j)) (fun j ↦ P j (d j)) ha hl
  refine le_antisymm (sup_le (intersectionStep_le P i) (ha i)) ?_
  rw [intersectionStep_def]
  exact ((Subquotient.independentLifts_iff _ _).mp he i).trans (sup_le_sup_right inf_le_left _)

end

end Submodule
