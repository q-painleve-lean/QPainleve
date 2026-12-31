/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Restrict

/-! # Nonempty images under open immersions -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

instance {X Y : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (U : X.Opens)
    [Nonempty U.toScheme] : Nonempty (f ''ᵁ U).toScheme := by
  exact (Scheme.Opens.nonempty_iff _).mpr (((Scheme.Opens.nonempty_iff U).mp
    inferInstance).image f)

end AlgebraicGeometry.Scheme.Hom
