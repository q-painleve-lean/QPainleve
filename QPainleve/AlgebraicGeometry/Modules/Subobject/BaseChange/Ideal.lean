/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Image
public import TauCeti.AlgebraicGeometry.IdealSheaf.Tensor.Pullback

/-! # Base change for ideal multiples of sheaves of modules -/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open CategoryTheory.Limits hiding pullback

universe u

/-- Ideal multiples pull back by image without any flatness condition. -/
theorem AlgebraicGeometry.Scheme.IdealSheafData.pulled_imageSubobject_tensorSheafι
    {X X' : Scheme.{u}} (I : X.IdealSheafData) (p : X' ⟶ X) (M : X.Modules) :
    pulled p (imageSubobject (I.tensorSheafι M)) =
      imageSubobject ((I.comap p).tensorSheafι ((pullback p).obj M)) := by
  rw [pulled_imageSubobject,
    ← imageSubobject_comp_eq_of_epi (Functor.LaxMonoidal.μ (pullback p) M I.sheaf),
    I.μ_pullback_map_tensorSheafι, imageSubobject_comp_eq_of_epi]
