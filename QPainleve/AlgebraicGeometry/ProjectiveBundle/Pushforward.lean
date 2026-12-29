/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.ProjectionFormula
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.Pushforward
import TauCeti.AlgebraicGeometry.ProjectiveBundle.TwistingSheaf

/-!
# Direct image of the structure sheaf of a projective bundle
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

open ProjectiveBundles projectiveBundle FiniteLocallyFreeSheaf

universe u

variable {X : Scheme.{u}}

namespace ProjectiveBundles.projectiveBundle

/-- The projective bundle of a vector bundle of nowhere zero rank has
structure sheaf with direct image isomorphic to the structure sheaf. -/
noncomputable def pushforwardUnitIso (E : FiniteLocallyFreeSheaf X)
    (h : ∀ x, E.rank x ≠ 0) :
    (Scheme.Modules.pushforward (projection X E.obj)).obj
      (𝟙_ (projectiveBundle X E.obj).Modules) ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.pushforward _).mapIso (unitIsoTwistingSheafZero X E.obj) ≪≫
    (symmetricPowerIsoPushforwardTwistingSheaf E (d := 0) (n := 0) rfl (fun _ ↦ h)).symm ≪≫
    eqToIso (symmetricPower_obj_obj 0 E) ≪≫
    (SheafOfModules.symmetricPowerZeroIso X.sheaf).app E.obj

end ProjectiveBundles.projectiveBundle

namespace LineBundleClass

/-- Pullback to the projective bundle of a vector bundle of nowhere zero
rank is injective on the Picard group. -/
theorem pullback_projection_injective (E : FiniteLocallyFreeSheaf X) (h : ∀ x, E.rank x ≠ 0) :
    Function.Injective (pullback (projection X E.obj)) :=
  pullback_injective_of_pushforward_unit _ (pushforwardUnitIso E h)

end LineBundleClass

end TauCeti.AlgebraicGeometry
