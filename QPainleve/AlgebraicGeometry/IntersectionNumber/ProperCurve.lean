/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.IntersectionNumber.Cartier
import TauCeti.AlgebraicGeometry.Curves.Projectivity
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Finite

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
  exact ⟨hJ.intersectionNumber_eq_zero_iff_sup_eq_top k h,
    hJ.intersectionNumber_eq_one_iff_isIso_sup k h⟩

end AlgebraicGeometry.Scheme.IdealSheafData
