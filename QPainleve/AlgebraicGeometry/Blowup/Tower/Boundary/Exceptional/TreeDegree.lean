/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Generation
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Integral
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Rigidity

/-! # Tree degree on the total transform at a boundary centre -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {n : ℕ}
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    [smooth : SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

include smooth in
/-- The total transform at a boundary centre has nonnegative tree degree after
twisting by the exceptional tail if the total intersections at the successive
occurrences of this centre are positive and weakly decreasing. -/
theorem hasNonnegativeTreeDegree_totalExceptional_alongBoundary
    (ht : IsClosedPointTower X (alongBoundary i J).2.toTower) (a : Fin n) :
    let M := alongBoundary i J
    let T := M.2.toTower
    letI : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    ∀ (L : LineBundleClass M.1) (N : InvertibleSheaf M.1),
      let q := fun b ↦ Chow.classIntersectionNumber k M.1 L (T.exceptionalClass b)
      let S := {b | a ≤ b ∧ (J b).val = (J a).val}
      AntitoneOn q S → (∀ b ∈ S, 0 < q b) → LineBundleClass.mk N = L * T.exceptionalTail a →
      HasNonnegativeTreeDegree k N (T.totalExceptional a).val (q a - 1).toNat := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have hr := ht.isRegularPointTower f
  have : IsIntegral M.1 := hr.isIntegral
  have h₀ :=
    X.bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace k
  obtain ⟨m, σ, E, ha, hs, h, -, hc⟩ :=
    exists_isExceptionalFlag_integral_alongBoundary (i := i) J hr a
  intro _ _ L N q S hm hp hN
  have hσ (j) : σ j ∈ S := (hs _).mp ⟨j, rfl⟩
  have he : E 0 = (T.totalExceptional a).val :=
    ht.eq_totalExceptional_of_mk_eq k h₀.surjective a (h.cartier 0)
      ((h.class_eq 0).trans (congrArg _ ha))
  rw [← he]
  have hdeg := h.hasNonnegativeTreeDegree_mul_exceptionalTail k hr 0
    (fun j _ ↦ (hc j).2.1) (fun j _ ↦ hr.centreResidueDegree_eq_one_of_isAlgClosed k (σ j))
    (fun j _ ↦ (hc j).2.2.le) ha.ge L
    (fun {_ _} _ _ hle ↦ hm (hσ _) (hσ _) (σ.monotone hle)) (hp _ (hσ _)) N hN
  simpa only [ha] using hdeg

end TauCeti.AlgebraicGeometry.BlowupTower
