/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Degree
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.Intersection

/-! # Scheme-theoretic intersections of degree one -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I J : X.IdealSheafData}

/-- Degree zero is equivalent to disjointness for a proper Cartier intersection. -/
theorem IsEffectiveCartier.intersectionNumber_eq_zero_iff_sup_eq_top
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [I.subscheme.IsProjectiveOver k]
    (hJ : J.IsEffectiveCartier) (h : (J.comap I.subschemeι).IsEffectiveCartier)
    (hd : topologicalKrullDim I.subscheme ≤ 1) :
    intersectionNumber k I.subschemeι (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ = 0 ↔
      I ⊔ J = ⊤ := by
  rw [intersectionNumber_def, pullback_inv, hJ.pullback_mk_toInvertibleSheaf h,
    h.eulerDegree_inv_mk_toInvertibleSheaf_eq_zero_iff_eq_top k hd]
  conv_rhs => rw [sup_comm I J, ← I.ker_subschemeι, ← map_comap_of_isClosedImmersion]
  exact ⟨fun h ↦ by rw [h, map_top], fun h ↦ top_unique
    (by simpa only [h, comap_top] using (J.comap I.subschemeι).comap_map_le I.subschemeι)⟩

/-- A Cartier divisor restricting to a Cartier divisor on a projective
curve meets it in one reduced rational point exactly in degree one. -/
theorem IsEffectiveCartier.intersectionNumber_eq_one_iff_isIso_sup
    (k : Type u) [Field k] [X.Over (Spec (.of k))] [I.subscheme.IsProjectiveOver k]
    (hJ : J.IsEffectiveCartier) (h : (J.comap I.subschemeι).IsEffectiveCartier)
    (hd : topologicalKrullDim I.subscheme ≤ 1) :
    intersectionNumber k I.subschemeι (LineBundleClass.mk hJ.toInvertibleSheaf)⁻¹ = 1 ↔
      IsIso ((I ⊔ J).subscheme ↘ Spec (.of k)) := by
  rw [intersectionNumber_def, pullback_inv, hJ.pullback_mk_toInvertibleSheaf h,
    isIso_sup_iff_isIso_comap_subschemeι,
    h.eulerDegree_inv_mk_toInvertibleSheaf_eq_one_iff_isIso k hd]

end AlgebraicGeometry.Scheme.IdealSheafData
