/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Finite-limit preservation in functor categories
-/

public section

namespace CategoryTheory.Limits

/-- A limit of functors that preserve finite limits also preserves finite limits. -/
theorem IsLimit.preservesFiniteLimits {C J D : Type*} [Category* C] [Category* J] [Category* D]
    [HasLimitsOfShape J D] {F : J ⥤ C ⥤ D} {c : Cone F} (hc : IsLimit c)
    (h : ∀ j, PreservesFiniteLimits (F.obj j)) : PreservesFiniteLimits c.pt := by
  have : PreservesFiniteLimits F.flip := preservesFiniteLimits_of_evaluation _ h
  exact preservesFiniteLimits_of_natIso (hc.conePointUniqueUpToIso (limit.isLimit F) ≪≫
    limitIsoFlipCompLim F).symm

end CategoryTheory.Limits
