/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.Core
public import QPainleve.CategoryTheory.Adjunction.EssentialImage
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward
import TauCeti.AlgebraicGeometry.Modules.Pushforward.Basic

/-! # Intrinsic test for a line pushed forward by a preimmersion -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.SheafOfModules (isInvertible)

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A module is the direct image of a line along a preimmersion exactly
when restriction is invertible and the adjunction unit recovers the module. -/
theorem mem_essImage_pushforward_line_iff {T Y : Scheme.{u}} (p : T ⟶ Y)
    [IsPreimmersion p] (M : Core Y.Modules) :
    ((isInvertible T).ι ⋙ pushforward p).core.essImage M ↔
      IsIso ((pullbackPushforwardAdjunction p).unit.app M.of) ∧
        isInvertible T ((pullback p).obj M.of) := by
  rw [Functor.mem_essImage_core_iff]
  exact (pullbackPushforwardAdjunction p).mem_essImage_ι_comp_iff (isInvertible T) M.of

end AlgebraicGeometry.Scheme.Modules
