/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Comparing supports with the same underlying set -/

public section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {X S Z W : Scheme.{u}}

/-- Replace a model of a universal homeomorphism by any universally
closed and universally injective parametrization of the same image.
The two projections of the common refinement are surjective. -/
theorem Hom.isUniversalHomeomorphism_comp_of_range_eq
    (f : X ⟶ S) (i : Z ⟶ X) (j : W ⟶ X) [IsUniversalHomeomorphism (i ≫ f)]
    [UniversallyClosed j] [UniversallyInjective j] (h : Set.range i = Set.range j) :
    IsUniversalHomeomorphism (j ≫ f) := by
  have H := IsPullback.of_hasPullback i j
  have hs : Surjective (Limits.pullback.snd i j) := by
    constructor
    rw [← Set.range_eq_univ, Pullback.range_snd_of_isPullback H, h]
    exact Set.preimage_range _
  have hf : Surjective (Limits.pullback.fst i j) := by
    constructor
    rw [← Set.range_eq_univ, Pullback.range_fst_of_isPullback H, ← h]
    exact Set.preimage_range _
  have hi : UniversallyInjective (Limits.pullback.fst i j) :=
    MorphismProperty.of_isPullback (P := @UniversallyInjective) H.flip inferInstance
  have : IsUniversalHomeomorphism (Limits.pullback.fst i j) :=
    (isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective _).mpr
      ⟨inferInstance, hi, hf⟩
  have : IsUniversalHomeomorphism (Limits.pullback.snd i j ≫ j ≫ f) := by
    rw [← Limits.pullback.condition_assoc]
    infer_instance
  exact IsUniversalHomeomorphism.of_comp_surjective (Limits.pullback.snd i j) _

end AlgebraicGeometry.Scheme
