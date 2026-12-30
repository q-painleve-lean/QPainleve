/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-! # Projectivity over a semisimple ring -/

public section

open CategoryTheory

universe u v

/-- Every module over a semisimple ring is a projective object. -/
theorem ModuleCat.projective_of_isSemisimpleRing (R : Type u) [Ring R] [IsSemisimpleRing R]
    (M : ModuleCat.{v} R) : Projective M := by
  have := Module.projective_of_isSemisimpleRing R M
  infer_instance
