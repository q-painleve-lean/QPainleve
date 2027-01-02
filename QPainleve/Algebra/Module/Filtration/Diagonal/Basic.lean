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

/-- The diagonal condition depends only on the submodules at the
chosen cuts, independently of the rest of the two filtrations. -/
theorem surjective_finite_projective_filtrationDiagonal_iff_of_eq
    {G : ι → ℤ → Submodule K M} {c l : ι → ℤ}
    (h : ∀ i, F i (c i) = G i (l i)) :
    (Function.Surjective (filtrationDiagonal F c) ∧
      Module.Finite K (intersectionStep F c) ∧ Module.Projective K (intersectionStep F c)) ↔
    (Function.Surjective (filtrationDiagonal G l) ∧
      Module.Finite K (intersectionStep G l) ∧ Module.Projective K (intersectionStep G l)) := by
  let P (A : ι → Submodule K M) :=
    Function.Surjective (LinearMap.pi fun i ↦ (A i).mkQ) ∧
      Module.Finite K ↥(⨅ i, A i) ∧ Module.Projective K ↥(⨅ i, A i)
  rw [filtrationDiagonal_def, filtrationDiagonal_def, intersectionStep_def, intersectionStep_def]
  exact iff_of_eq (congrArg P (funext h))

end

end Submodule
