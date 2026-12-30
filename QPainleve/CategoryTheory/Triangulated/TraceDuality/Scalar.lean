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

/-- At an object with only scalar endomorphisms the trace pairing is perfect
as soon as the trace itself is bijective. -/
theorem bijective_compPairing_self_of_bijective (τ : (P ⟶ Q) →ₗ[k] E)
    (hτ : Function.Bijective τ) (hP : ∀ f : P ⟶ P, ∃ r : k, f = r • 𝟙 P) :
    Function.Bijective (compPairing τ P) := by
  constructor
  · intro f g h
    apply hτ.injective
    simpa using LinearMap.congr_fun h (𝟙 P)
  · intro l
    obtain ⟨f, hf⟩ := hτ.surjective (l (𝟙 P))
    refine ⟨f, LinearMap.ext fun g ↦ ?_⟩
    obtain ⟨r, rfl⟩ := hP g
    simp [hf]

variable [HasShift C ℤ] {d : ℤ}

private theorem bijective_compPairing_shift_of_subsingleton (τ : (P ⟶ Q⟦d⟧) →ₗ[k] E)
    (n : ℤ) (h₁ : Subsingleton (P ⟶ X⟦n⟧)) (h₂ : Subsingleton (X ⟶ Q⟦d - n⟧)) :
    Function.Bijective (compPairing τ (X⟦n⟧)) := by
  have : Subsingleton (X⟦n⟧ ⟶ Q⟦d⟧) :=
    ((shiftEquiv C n).toAdjunction.homEquiv X (Q⟦d⟧)).subsingleton_congr.mpr
      ((Linear.homCongr k (Iso.refl X) ((shiftFunctorAdd' C d (-n) (d - n)
        (sub_eq_add_neg d n).symm).app Q)).toEquiv.subsingleton_congr.mp h₂)
  exact Function.bijective_of_subsingleton' _

/-- Duality holds automatically where both graded Hom spaces vanish. -/
theorem hasTraceDuality_of_subsingleton (τ : (P ⟶ Q⟦d⟧) →ₗ[k] E)
    (h₁ : ∀ n : ℤ, Subsingleton (P ⟶ X⟦n⟧)) (h₂ : ∀ n : ℤ, Subsingleton (X ⟶ Q⟦n⟧)) :
    hasTraceDuality τ X :=
  (hasTraceDuality_iff τ X).mpr fun n ↦
    bijective_compPairing_shift_of_subsingleton τ n (h₁ n) (h₂ _)

/-- For an exceptional source, a bijective trace concentrated in degree d
already gives duality on the source. -/
theorem hasTraceDuality_self_of_bijective (τ : (P ⟶ Q⟦d⟧) →ₗ[k] E)
    (hτ : Function.Bijective τ) (hP : ∀ f : P ⟶ P, ∃ r : k, f = r • 𝟙 P)
    (h₁ : ∀ n : ℤ, n ≠ 0 → Subsingleton (P ⟶ P⟦n⟧))
    (h₂ : ∀ n : ℤ, n ≠ d → Subsingleton (P ⟶ Q⟦n⟧)) :
    hasTraceDuality τ P := by
  rw [hasTraceDuality_iff]
  intro n
  by_cases hn : n = 0
  · subst n
    exact bijective_compPairing_of_retract τ ((shiftFunctorZero C ℤ).app P).retract
      (bijective_compPairing_self_of_bijective τ hτ hP)
  · exact bijective_compPairing_shift_of_subsingleton τ n (h₁ n hn) (h₂ _ (by lia))

end CategoryTheory.Linear
