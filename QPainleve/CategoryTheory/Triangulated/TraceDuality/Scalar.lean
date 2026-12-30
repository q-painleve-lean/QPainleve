/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Basic

/-! # Trace duality on orthogonal objects and exceptional sources -/

public section

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C]
    {k : Type*} [CommSemiring k] [Linear k C]
    {E : Type*} [AddCommMonoid E] [Module k E] {P Q X : C}

variable [HasShift C ℤ]

private theorem bijective_compPairing_shift_of_subsingleton (τ : (P ⟶ Q) →ₗ[k] E)
    (n : ℤ) (h₁ : Subsingleton (P ⟶ X⟦n⟧)) (h₂ : Subsingleton (X ⟶ Q⟦-n⟧)) :
    Function.Bijective (compPairing τ (X⟦n⟧)) := by
  have : Subsingleton (X⟦n⟧ ⟶ Q) :=
    ((shiftEquiv C n).toAdjunction.homEquiv X Q).subsingleton_congr.mpr h₂
  exact Function.bijective_of_subsingleton' _

/-- Duality holds automatically where both graded Hom modules vanish. -/
theorem hasTraceDuality_of_subsingleton (τ : (P ⟶ Q) →ₗ[k] E)
    (h₁ : ∀ n : ℤ, Subsingleton (P ⟶ X⟦n⟧)) (h₂ : ∀ n : ℤ, Subsingleton (X ⟶ Q⟦n⟧)) :
    hasTraceDuality τ X :=
  (hasTraceDuality_iff τ X).mpr fun n ↦
    bijective_compPairing_shift_of_subsingleton τ n (h₁ n) (h₂ _)

/-- A bijective trace gives duality on a source with scalar endomorphisms when the
graded maps from the source to itself and to the target are concentrated in degree zero. -/
theorem hasTraceDuality_self_of_bijective (τ : (P ⟶ Q) →ₗ[k] E)
    (hτ : Function.Bijective τ) (hP : ∀ f : P ⟶ P, ∃ r : k, f = r • 𝟙 P)
    (h₁ : ∀ n : ℤ, n ≠ 0 → Subsingleton (P ⟶ P⟦n⟧))
    (h₂ : ∀ n : ℤ, n ≠ 0 → Subsingleton (P ⟶ Q⟦n⟧)) :
    hasTraceDuality τ P := by
  rw [hasTraceDuality_iff]
  intro n
  by_cases hn : n = 0
  · subst n
    exact bijective_compPairing_of_retract τ ((shiftFunctorZero C ℤ).app P).retract
      (bijective_compPairing_self_of_bijective τ hτ hP)
  · exact bijective_compPairing_shift_of_subsingleton τ n (h₁ n hn) (h₂ _ (neg_ne_zero.mpr hn))

variable {d : ℤ}

/-- Orthogonality to both ends gives duality for a trace in any degree. -/
theorem hasTraceDuality_of_subsingleton_shift (τ : (P ⟶ Q⟦d⟧) →ₗ[k] E)
    (h₁ : ∀ n : ℤ, Subsingleton (P ⟶ X⟦n⟧)) (h₂ : ∀ n : ℤ, Subsingleton (X ⟶ Q⟦n⟧)) :
    hasTraceDuality τ X :=
  hasTraceDuality_of_subsingleton τ h₁ fun n ↦
    ((shiftFunctorAdd C d n).app Q).homToEquiv.subsingleton_congr.mp (h₂ (d + n))

/-- For an exceptional source, a bijective trace concentrated in degree `d`
gives duality on the source. -/
theorem hasTraceDuality_self_of_bijective_shift (τ : (P ⟶ Q⟦d⟧) →ₗ[k] E)
    (hτ : Function.Bijective τ) (hP : ∀ f : P ⟶ P, ∃ r : k, f = r • 𝟙 P)
    (h₁ : ∀ n : ℤ, n ≠ 0 → Subsingleton (P ⟶ P⟦n⟧))
    (h₂ : ∀ n : ℤ, n ≠ d → Subsingleton (P ⟶ Q⟦n⟧)) :
    hasTraceDuality τ P :=
  hasTraceDuality_self_of_bijective τ hτ hP h₁ fun n hn ↦
    ((shiftFunctorAdd C d n).app Q).homToEquiv.subsingleton_congr.mp (h₂ (d + n) (by lia))

end CategoryTheory.Linear
