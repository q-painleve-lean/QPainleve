/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Triangle
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Basic
public import Mathlib.CategoryTheory.Triangulated.Generators

/-! # The thick subcategory on which a trace pairing gives duality -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open scoped ZeroObject

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
  {k : Type*} [CommSemiring k] [Linear k C]
  {E : Type*} [AddCommMonoid E] [Module k E] {P Q : C}
  (τ : (P ⟶ Q) →ₗ[k] E)

instance : (hasTraceDuality τ).IsStableUnderRetracts where
  of_retract r h := by
    rw [hasTraceDuality_iff] at h ⊢
    exact fun n ↦ bijective_compPairing_of_retract τ (r.map (shiftFunctor C n)) (h n)

instance : (hasTraceDuality τ).IsStableUnderShift ℤ where
  isStableUnderShiftBy a := ⟨fun X h ↦ by
    change hasTraceDuality τ (X⟦a⟧)
    rw [hasTraceDuality_iff] at h ⊢
    exact fun b ↦ bijective_compPairing_of_retract τ
      (((shiftFunctorAdd C a b).app X).symm.retract) (h (a + b))⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C]

instance : (hasTraceDuality τ).ContainsZero where
  exists_zero := by
    refine ⟨0, isZero_zero _, (hasTraceDuality_iff _ _).mpr fun n ↦ ?_⟩
    have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
    have : Subsingleton (P ⟶ (0 : C)⟦n⟧) := ⟨hz.eq_of_tgt⟩
    have : Subsingleton ((0 : C)⟦n⟧ ⟶ Q) := ⟨hz.eq_of_src⟩
    exact Function.bijective_of_subsingleton' _

variable [Pretriangulated C] {l : Type*} [CommRing l] [Linear l C]
  {N : Type*} [AddCommGroup N] [Module l N] [∀ X : C, IsSemisimpleModule l (P ⟶ X)]
  (t : (P ⟶ Q) →ₗ[l] N)

instance : (hasTraceDuality t).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ ↦ by
    rw [hasTraceDuality_iff]
    intro n
    have h := Triangle.shift_distinguished _ hT n
    have e₁ : hasTraceDuality t (T.obj₁⟦n⟧) := (hasTraceDuality t).le_shift n _ h₁
    have e₃ : hasTraceDuality t (T.obj₃⟦n⟧) := (hasTraceDuality t).le_shift n _ h₃
    rw [hasTraceDuality_iff] at h₁ h₃ e₁ e₃
    exact bijective_compPairing_of_distTriang t h (h₁ n) (h₃ n)
      (e₁ 1).surjective (e₃ (-1)).injective

instance : (hasTraceDuality t).IsTriangulated where

open CategoryTheory.ObjectProperty

/-- Duality on a generator and on the middle term gives duality on the fiber
when the last term belongs to the thick envelope of the generator. -/
theorem hasTraceDuality.fiber {t : (P ⟶ Q) →ₗ[l] N} {A : C} {T : Triangle C}
    (hA : hasTraceDuality t A) (hX : hasTraceDuality t T.obj₂)
    (hT : T ∈ distTriang _) (hY : (singleton A).triangEnvelope T.obj₃) :
    hasTraceDuality t T.obj₁ := by
  have h : (singleton A).triangEnvelope ≤ hasTraceDuality t :=
    (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr hA)
  exact (hasTraceDuality t).ext_of_isTriangulatedClosed₁ T hT hX (h _ hY)

end CategoryTheory.Linear
