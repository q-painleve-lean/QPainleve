/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Module.Filtration.Intersection
public import QPainleve.LinearAlgebra.Quotient.Subquotient.Restriction.Basic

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

/-- A surjective diagonal at the maximum of two cuts gives independent lifts
when each maximum step is the intersection of its endpoints. This needs
neither a finite family nor monotonicity away from the endpoints. -/
theorem independentLifts_of_surjective_filtrationDiagonal_sup
    {F : ι → ℤ → Submodule K M} {c l : ι → ℤ}
    (he : ∀ i, F i ((c ⊔ l) i) = F i (c i) ⊓ F i (l i))
    (hs : Function.Surjective (filtrationDiagonal F (c ⊔ l))) :
    Subquotient.IndependentLifts (fun i ↦ F i (c i)) (fun i ↦ F i (l i)) := by
  apply Subquotient.independentLifts_of_surjective_pi_mkQ_inf
  rw [filtrationDiagonal_def] at hs
  exact Subquotient.surjective_pi_mkQ_of_le _ (fun i ↦ F i ((c ⊔ l) i)) (fun i ↦ (he i).le) hs

end

end Submodule
