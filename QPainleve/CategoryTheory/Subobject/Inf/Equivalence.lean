/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Subobject.Limits
import TauCeti.CategoryTheory.Subobject.Equivalence
import Mathlib.Order.Bounds.OrderIso

/-! # Arbitrary intersections under an equivalence -/

public noncomputable section

open CategoryTheory Limits

universe v w

namespace CategoryTheory.Functor

variable {C : Type*} [Category* C] [LocallySmall.{v} C] [WellPowered.{v} C] [HasWidePullbacks.{v} C]
    {D : Type*} [Category* D] [LocallySmall.{w} D] [WellPowered.{w} D] [HasWidePullbacks.{w} D]
    (F : C ⥤ D) [F.IsEquivalence] {I : Type*} {M : C} (U : I → Subobject M)

/-- An equivalence preserves intersections computed on either side as
subobjects, without a size bound on the indexing type. -/
theorem mk_map_iInf_arrow_of_equivalence :
    Subobject.mk (F.map (⨅ i, U i).arrow) = ⨅ i, Subobject.mk (F.map (U i).arrow) := by
  let e := F.asEquivalence.subobjectOrderIso M
  have he (V : Subobject M) : e V = Subobject.mk (F.map V.arrow) := by
    have h := F.asEquivalence.subobjectOrderIso_mk M V.arrow
    rw [Subobject.mk_arrow] at h
    exact h
  simp only [← he]
  have h := e.isGLB_image'.mpr ((Subobject.completeSemilatticeInf.{v} (B := M)).isGLB_sInf
    (Set.range U))
  rw [← Set.range_comp] at h
  exact h.unique ((Subobject.completeSemilatticeInf.{w} (B := F.obj M)).isGLB_sInf _)

end CategoryTheory.Functor
