/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

/-!
# Properness of closed subschemes over a base
-/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

universe u

/-- Every closed subscheme of a proper scheme over a base is proper over that base. -/
instance isProper_over {X S : Scheme.{u}} [X.Over S] [IsProper (X ↘ S)] (I : X.IdealSheafData) :
    IsProper (I.subscheme ↘ S) := by
  rw [over_eq_subschemeι_comp]
  infer_instance

end AlgebraicGeometry.Scheme.IdealSheafData
