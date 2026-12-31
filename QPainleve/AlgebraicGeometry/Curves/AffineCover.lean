/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.AffineCover
public import TauCeti.AlgebraicGeometry.Curves.Basic

/-! # Affine covers of curves -/

public section

namespace AlgebraicGeometry

universe u

namespace Scheme

/-- Two affine opens covering a curve have nonempty intersection: a disjoint
union of two affine opens would make the curve affine. -/
theorem IsCurveOver.nonempty_inf (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    Nonempty (U ⊓ V : X.Opens) := by
  exact hU.nonempty_inf_of_not_isAffine hV (IsCurveOver.not_isAffine k X) hUV

end Scheme

end AlgebraicGeometry
