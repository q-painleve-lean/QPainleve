/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic

/-! # Affine covers of curves -/

public section

namespace AlgebraicGeometry

universe u

/-- Two affine opens covering a non-affine scheme must intersect. -/
theorem IsAffineOpen.nonempty_inf_of_not_isAffine {X : Scheme.{u}} {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hX : ¬ IsAffine X) (hUV : U ⊔ V = ⊤) :
    Nonempty (U ⊓ V : X.Opens) := by
  by_contra h
  have hd : Disjoint U V := by
    rw [disjoint_iff, ← TopologicalSpace.Opens.not_nonempty_iff_eq_bot,
      ← TopologicalSpace.Opens.nonempty_coeSort]
    exact h
  have ha := hU.sup_of_disjoint hV hd
  rw [hUV] at ha
  have : IsAffine (⊤ : X.Opens).toScheme := ha
  exact hX (IsAffine.of_isIso X.topIso.inv)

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
