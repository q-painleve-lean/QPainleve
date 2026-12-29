/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IntersectionNumber.Cartier
import QPainleve.AlgebraicGeometry.IdealSheaf.Intersection
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! # Cartier intersections of degree zero or one on a proper integral curve -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

/-- On a proper integral subscheme of dimension at most one, a Cartier
restriction has degree zero exactly for an empty intersection, and degree
one exactly for a single reduced rational point. -/
theorem IsEffectiveCartier.intersectionNumber_zero_one_of_proper
    (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    {I J : X.IdealSheafData} [IsIntegral I.subscheme] [IsProper (I.subscheme ↘ Spec (.of k))]
    (hJ : J.IsEffectiveCartier) (h : (J.comap I.subschemeι).IsEffectiveCartier)
    (hd : topologicalKrullDim I.subscheme ≤ 1) :
    let d := intersectionNumber k I.subschemeι (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹
    (d = 0 ↔ I ⊔ J = ⊤) ∧ (d = 1 ↔ IsIso ((I ⊔ J).subscheme ↘ Spec (.of k))) := by
  have := Scheme.isProjectiveOver_of_topologicalKrullDim_le_one (k := k) hd
  have : RelativeDimensionLE 1 (I.subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hd
  have := h.isFinite_subschemeι_comp (f := I.subscheme ↘ Spec (.of k))
  dsimp only
  rw [intersectionNumber_inv_mk_toInvertibleSheaf k _ hJ h default]
  constructor
  · rw [Nat.cast_eq_zero, finrank_subschemeι_comp_eq_zero_iff,
      sup_eq_top_iff_comap_subschemeι_eq_top]
  · rw [isIso_sup_iff_isIso_comap_subschemeι, (J.comap I.subschemeι).over_eq_subschemeι_comp,
      Scheme.Hom.isIso_iff_finrank_eq_one _ default, Nat.cast_eq_one]

end AlgebraicGeometry.Scheme.IdealSheafData
