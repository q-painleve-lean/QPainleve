/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Point

import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Components
import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.SelfIntersection
import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.ResidueDegree
import TauCeti.AlgebraicGeometry.RationalPoint.AlgClosed

/-!
# Repeated centers on the boundary of a surface

The exceptional curve created at a closed boundary point meets the new boundary
in that point. A second blowup there separates the two curves and changes the
self-intersection from `-e` to `-2e`, where `e` is the degree of the point. All later
blowups along the boundary leave this strict transform unchanged.

This is the obstruction to repeated internal centers in the root-free case of
Gross, Hacking and Keel, [*Moduli of surfaces with an anti-canonical cycle*,
proof of Theorem 4.7](https://arxiv.org/html/1211.6367v5#S4.Thmtheorem7).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry LineBundleClass Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

open QPainleve

variable {D X Y : Scheme.{u}} {i : D ⟶ X} {n : ℕ}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    [IsIntegral X] [IsClosedImmersion i]
    (J : Fin n → {I : D.IdealSheafData // I.IsEffectiveCartier})

/-- Two consecutive occurrences of a centre give an internal regular integral
curve in the difference class. Its self-intersection is the minus twice
the degree of the original closed point on the boundary. -/
theorem exists_internal_curve_of_consecutive_center
    (ht : IsRegularPointTower X (alongBoundary i J).2.toTower)
    {p : D} {a b : Fin n} (ha : (J a).val = (D.fromSpecResidueField p).ker)
    (hab : a < b) (heq : (J a).val = (J b).val)
    (hn : ∀ c, a < c → c < b → (J c).val ≠ (J a).val) :
    let M := alongBoundary i J
    let T := M.2.toTower
    let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    ∃ (C : M.1.IdealSheafData) (hC : C.IsEffectiveCartier),
      IsRegular C.subscheme ∧ IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
      Disjoint (C.support : Set M.1) (Set.range M.2.boundaryι) ∧
      (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = T.exceptionalClass a / T.exceptionalClass b ∧
      Chow.classIntersectionNumber k M.1 (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ =
          -2 * ((i ≫ X ↘ Spec (.of k)).residueDegree p : ℤ) := by
  let f := X ↘ Spec (.of k)
  have : IsNoetherian X := isNoetherian_of_finiteType f
  let M := alongBoundary i J
  let T := M.2.toTower
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  obtain ⟨C, hC, hreg, hint, hdim, hrest, hclass⟩ :=
    hasBoundaryCurve_iff.mp ((hasExceptionalComponents_alongBoundary J ht).consecutive
      a b hab heq.symm hn)
  refine ⟨C, hC, hreg, hint, hdim, Set.disjoint_left.mpr ?_, hclass, ?_⟩
  · rintro _ hCmem ⟨y, rfl⟩
    have hy : y ∈ ((C.comap M.2.boundaryι).support : Set D) := by
      simpa only [support_comap, Closeds.coe_preimage, Set.mem_preimage] using hCmem
    simp [M, hrest] at hy
  · rw [hclass, ht.classIntersectionNumber_div_exceptionalClass_self k hab.ne,
      centreResidueDegree_alongBoundary k J ht a ha,
      centreResidueDegree_alongBoundary k J ht b (heq.symm.trans ha)]
    ring

variable [IsAlgClosed k] [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]
    (hJ : ∀ j, ∃ p : D, IsClosed ({p} : Set D) ∧ (J j).val = (D.fromSpecResidueField p).ker)

include hJ

/-- A repeated reduced point among the Cartier centers on a fixed boundary produces a
regular integral curve of self-intersection `-2` disjoint from the final boundary.
The two occurrences can be separated by any number of other blowups, and the
curve persists through all later centers. -/
theorem exists_internal_minus_two_curve_of_repeated_center
    {a b : Fin n} (hab : a ≠ b) (heq : (J a).val = (J b).val) :
    let M := alongBoundary i J
    let : M.1.Over (Spec (.of k)) := ⟨M.2.toTower.toBase ≫ (X ↘ Spec (.of k))⟩
    ∃ (C : M.1.IdealSheafData) (hC : C.IsEffectiveCartier),
      IsRegular C.subscheme ∧ IsIntegral C.subscheme ∧ topologicalKrullDim C.subscheme = 1 ∧
      Disjoint (C.support : Set M.1) (Set.range M.2.boundaryι) ∧
      Chow.classIntersectionNumber k M.1 (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹
        (LineBundleClass.mk hC.toInvertibleSheaf)⁻¹ = -2 := by
  classical
  wlog hlt : a < b generalizing a b
  · exact this hab.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hab.symm)
  let s := Finset.univ.filter fun c ↦ (J c).val = (J a).val
  obtain ⟨c, hcs, hac, hmin⟩ := Finset.exists_next_right (s := s) (x := a)
    ⟨b, by simp [s, heq], hlt⟩
  have hc := (Finset.mem_filter.mp hcs).2
  have hn : ∀ j, a < j → j < c → (J j).val ≠ (J a).val :=
    fun j hj hj' h ↦ hj'.not_ge (hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩) hj)
  obtain ⟨p, hp, ha⟩ := hJ a
  have ht := (isClosedPointTower_alongBoundary i J hJ).isRegularPointTower (X ↘ Spec (.of k))
  obtain ⟨C, hC, hreg, hint, hdim, hdis, _, hsq⟩ :=
    exists_internal_curve_of_consecutive_center (i := i) k J ht ha hac hc.symm hn
  exact ⟨C, hC, hreg, hint, hdim, hdis, by
    rwa [(i ≫ X ↘ Spec (.of k)).residueDegree_eq_one_of_isClosed hp, Nat.cast_one, mul_one] at hsq⟩

end TauCeti.AlgebraicGeometry.BlowupTower
