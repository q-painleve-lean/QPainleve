/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
public import QPainleve.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.Range
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Universal homeomorphisms on support after base change -/

public section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

variable {X Y S T Z W : Scheme.{u}}

namespace Modules

variable (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (f : X ⟶ S)

/-- If a model of the support is a universal homeomorphism over
the base, the same holds for any universally closed, universally
injective model after base change. -/
theorem isUniversalHomeomorphism_support_of_isPullback {p : Y ⟶ X} {q : Y ⟶ T}
    {g : T ⟶ S} (H : IsPullback p q f g) (i : Z ⟶ X)
    [IsUniversalHomeomorphism (i ≫ f)] (hi : Set.range i = M.stalkSupport)
    (j : W ⟶ Y) [UniversallyClosed j] [UniversallyInjective j]
    (hj : Set.range j = ((pullback p).obj M).stalkSupport) :
    IsUniversalHomeomorphism (j ≫ q) := by
  have H' := IsPullback.of_hasPullback i p
  have : IsUniversalHomeomorphism (Limits.pullback.snd i p ≫ q) :=
    MorphismProperty.of_isPullback (P := @IsUniversalHomeomorphism) (H'.paste_vert H) inferInstance
  apply q.isUniversalHomeomorphism_comp_of_range_eq (Limits.pullback.snd i p) j
  rw [Pullback.range_snd_of_isPullback H', hi, hj, stalkSupport_pullback]

end Modules

end AlgebraicGeometry.Scheme
