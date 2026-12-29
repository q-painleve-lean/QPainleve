/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Linear.Coevaluation.Projective
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal

import TauCeti.CategoryTheory.Localization.Bousfield

/-! # Simultaneous coevaluation for pairwise orthogonal objects -/

public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {C : Type*} [Category* C] {ι : Type*} {X : C}

/-- Assemble individual universal maps by a single biproduct lift.
For each target, only its own summand can contribute. -/
theorem Limits.biproduct.bijective_precomp_lift_of_orthogonal
    [HasZeroMorphisms C] {S : ι → C} {s : Set ι} {Y : s → C} [HasBiproduct Y] (f : ∀ i, X ⟶ Y i)
    (h : ∀ i : s, Function.Bijective (fun g : Y i ⟶ S i ↦ f i ≫ g))
    (h₀ : ∀ (i : s) (j : ι), i.val ≠ j → ∀ g : Y i ⟶ S j, g = 0)
    (hs : ∀ j ∉ s, Subsingleton (X ⟶ S j)) (j : ι) :
    Function.Bijective (fun g : ⨁ Y ⟶ S j ↦ biproduct.lift f ≫ g) := by
  by_cases hj : j ∈ s
  · let i : s := ⟨j, hj⟩
    have hπ := ObjectProperty.isLocal_biproduct_π (X := Y) (j := i)
      (P := ObjectProperty.singleton (S j)) (by
        intro l hl N g hN
        obtain rfl : S j = N := by simpa using hN
        exact h₀ l j (fun e ↦ hl (Subtype.ext e)) g)
    rw [← Function.Bijective.of_comp_iff _ (hπ (S j) (by simp))]
    simpa only [Function.comp_def, biproduct.lift_π_assoc] using h i
  · have := hs j hj
    have : Subsingleton (⨁ Y ⟶ S j) := by
      refine ⟨fun a b ↦ biproduct.hom_ext' _ _ fun l ↦ ?_⟩
      have hz := h₀ l j fun e ↦ hj (e ▸ l.property)
      exact (hz _).trans (hz _).symm
    exact Function.bijective_of_subsingleton' _

variable [Preadditive C] [HasFiniteBiproducts C] [IsIdempotentComplete C]
    {R : Type*} [CommSemiring R] [Linear R C] {S : ι → C}

/-- Given a pairwise orthogonal family with scalar endomorphisms, realize
all maps from X to the family by a single map into its closure under
finite biproducts and retracts. Finiteness is needed only on the support. -/
theorem HomOrthogonal.exists_bijective_precomp
    (ho : HomOrthogonal S) {s : Set ι} (hs : s.Finite)
    (hz : ∀ i ∉ s, Subsingleton (X ⟶ S i))
    (hEnd : ∀ i ∈ s, Function.Surjective (algebraMap R (End (S i))))
    (hf : ∀ i ∈ s, Module.Finite R (X ⟶ S i))
    (hp : ∀ i ∈ s, Module.Projective R (X ⟶ S i))
    (P : ObjectProperty C) [P.IsClosedUnderFiniteProducts] [P.IsStableUnderRetracts]
    (hP : ∀ i ∈ s, P (S i)) :
    ∃ (Y : C) (_ : P Y) (f : X ⟶ Y),
      ∀ i, Function.Bijective (fun g : Y ⟶ S i ↦ f ≫ g) := by
  have := hs.to_subtype
  have h (i : s) := by
    have := hf i i.property
    have := hp i i.property
    exact Linear.exists_bijective_leftComp_of_finite_projective (X := X) (hEnd i i.property)
  choose Y n a f he using h
  refine ⟨⨁ Y, P.prop_of_isLimit_fan (biproduct.isLimit _) (fun i ↦ ?_), biproduct.lift f,
    biproduct.bijective_precomp_lift_of_orthogonal f he ?_ hz⟩
  · exact P.prop_of_retract (a i)
      (P.prop_of_isLimit_fan (biproduct.isLimit _) (fun _ ↦ hP i i.property))
  · intro i j hij g
    have hzero : (a i).r ≫ g = 0 := by
      apply biproduct.hom_ext'
      intro l
      rw [comp_zero]
      exact ho.eq_zero hij _
    simpa [← Category.assoc] using congrArg ((a i).i ≫ ·) hzero

end CategoryTheory
