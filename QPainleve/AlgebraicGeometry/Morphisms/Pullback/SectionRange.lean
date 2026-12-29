/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Fibers of an inverse image of the range of a section -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {p : Y ⟶ X} {q : Y ⟶ T} {f : X ⟶ S} {g : T ⟶ S}
    (H : IsPullback p q f g)

include H

/-- If a map into the total space has injective composite universally,
then the new projection is injective on the inverse image of its range. -/
theorem injOn_preimage_range_of_universallyInjective {Z : Scheme.{u}} (i : Z ⟶ X)
    [UniversallyInjective (i ≫ f)] : Set.InjOn q (p ⁻¹' Set.range i) := by
  let E := IsPullback.of_hasPullback i p
  have : UniversallyInjective (pullback.snd i p ≫ q) :=
    MorphismProperty.of_isPullback (E.paste_vert H) inferInstance
  rw [← Scheme.Pullback.range_snd_of_isPullback E]
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ h
  exact congrArg (⇑(pullback.snd i p))
    ((pullback.snd i p ≫ q).injective h)

/-- The image of the inverse image of a supported subset over a set of
base points consists of the original subset over the image of those points. -/
theorem image_preimage_inter_preimage (A : Set T) (Z : Set X) :
    p '' (q ⁻¹' A ∩ p ⁻¹' Z) = f ⁻¹' (g '' A) ∩ Z := by
  rw [Set.image_inter_preimage, Scheme.image_preimage_eq_of_isPullback H.flip]

end CategoryTheory.IsPullback
