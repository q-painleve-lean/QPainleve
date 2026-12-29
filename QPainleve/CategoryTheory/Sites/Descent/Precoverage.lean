/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ObjectProperty

/-! # Checking locality of a fibrewise property on generating families -/

public section

open CategoryTheory Opposite Bicategory

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.ObjectProperty

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

/-- To descend a property from a covering sieve it suffices to descend
it from each family of a precoverage generating the topology. -/
theorem IsLocal.of_precoverage (P : F.ObjectProperty) (K : Precoverage C)
    [K.IsStableUnderComposition] [K.IsStableUnderBaseChange] [K.HasIsos]
    (h : ∀ {U : C} {I : Type (max u v)} {V : I → C} (f : ∀ i, V i ⟶ U),
      Presieve.ofArrows V f ∈ K.coverings U → ∀ M : F.obj ⟨op U⟩,
        (∀ i, P.prop _ ((F.map (f i).op.toLoc).toFunctor.obj M)) → P.prop _ M) :
    P.IsLocal K.toGrothendieck where
  prop_of_covering {U M R} hR hM := by
    rw [← Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck] at hR
    obtain ⟨T, hT, l⟩ := hR
    obtain ⟨I, V, f, rfl⟩ := T.exists_eq_ofArrows
    exact h f hT M fun i ↦ hM _ (l _ _ (Presieve.ofArrows.mk i))

end CategoryTheory.Pseudofunctor.ObjectProperty
