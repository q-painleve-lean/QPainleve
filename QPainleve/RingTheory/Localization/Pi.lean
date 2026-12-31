/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
import TauCeti.RingTheory.Localization.Pi

/-! # Projections from products of commutative rings -/

public section

/-- Projection onto a factor of an arbitrary product of commutative rings
is of finite presentation, since it is a principal localization. -/
theorem Pi.finitePresentation_evalRingHom {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
    (i : ι) : (Pi.evalRingHom B i).FinitePresentation := by
  classical
  let : Algebra (∀ j, B j) (B i) := (Pi.evalRingHom B i).toAlgebra
  have := Pi.isLocalization_away_single (B := B) i
  exact IsLocalization.Away.finitePresentation (S := B i) (Pi.single i (1 : B i) : ∀ j, B j)
