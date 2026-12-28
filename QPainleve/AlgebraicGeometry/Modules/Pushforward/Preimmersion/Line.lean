/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Core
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
  constructor
  · rintro ⟨L, ⟨e⟩⟩
    let a : (pushforward p).obj L.of.obj ≅ M.of := e.hom.iso
    refine ⟨(pullbackPushforwardAdjunction p).isIso_unit_app_iff_mem_essImage.mpr
      ⟨L.of.obj, ⟨a⟩⟩, ?_⟩
    let b := (pullback p).mapIso a.symm ≪≫
      asIso ((pullbackPushforwardAdjunction p).counit.app L.of.obj)
    exact (isInvertible T).prop_of_iso b.symm L.of.property
  · rintro ⟨hu, hL⟩
    exact ⟨⟨⟨_, hL⟩⟩, ⟨Core.isoMk (asIso ((pullbackPushforwardAdjunction p).unit.app M.of)).symm⟩⟩

end AlgebraicGeometry.Scheme.Modules
