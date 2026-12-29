/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-! # Restriction of a retraction to the image of a section -/

public section

/-- A retraction identifies the image of any continuous section with
the base, without a separation hypothesis. -/
theorem Function.LeftInverse.isHomeomorph_domRestrict_range {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {g : Y → X}
    (h : Function.LeftInverse f g) (hf : Continuous f) (hg : Continuous g) :
    IsHomeomorph ((Set.range g).domRestrict f) := by
  refine isHomeomorph_iff_exists_inverse.mpr
    ⟨hf.comp continuous_subtypeVal, Set.rangeFactorization g, ?_, h, hg.rangeFactorization⟩
  rintro ⟨_, y, rfl⟩
  exact Subtype.ext (congrArg g (h y))
