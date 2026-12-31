/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Over
public import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Pasting scheme pullbacks over a base
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

/-- Pasting the pullback along a morphism over the base gives a pullback over the
same base, with structure map through the second projection. -/
theorem AlgebraicGeometry.Scheme.Hom.isPullback_fst_snd_comp_of_isOver
    {X U V A B : Scheme.{u}} (j : X ⟶ U) [X.Over A] [U.Over A] [j.IsOver A]
    {p : V ⟶ U} {v : V ⟶ B} {f : B ⟶ A} (H : IsPullback p v (U ↘ A) f) :
    IsPullback (Limits.pullback.fst j p) (Limits.pullback.snd j p ≫ v) (X ↘ A) f := by
  simpa only [HomIsOver.comp_over] using (IsPullback.of_hasPullback j p).paste_vert H
