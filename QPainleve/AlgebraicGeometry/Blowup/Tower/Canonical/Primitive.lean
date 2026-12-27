/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Picard
public import TauCeti.Algebra.Module.Primitive.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection

/-!
# Primitivity of the canonical class after a point blowup

The exceptional entries in the canonical Picard marking give retractions to
the integers. This works over a perfect field and allows infinitely near points.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass

namespace TauCeti.AlgebraicGeometry.BlowupTower

universe v

variable (k : Type v) [Field k] [PerfectField k] {Y W : Scheme.{v}}
  [Y.Over (Spec (.of k))] [SmoothOfRelativeDimension 2 (Y ↘ Spec (.of k))]
  [IsIntegral Y] [IsNoetherian Y] {n : ℕ} {T : BlowupTower Y n W}

/-- The canonical class on a nonempty tower of closed-point blowups of a smooth
surface is primitive. Any total exceptional coordinate gives an integral witness. -/
theorem IsClosedPointTower.isPrimitive_canonicalClass
    (hT : IsClosedPointTower Y T) (hn : 0 < n) :
    letI : W.Over (Spec (.of k)) := ⟨T.toBase ≫ Y ↘ Spec (.of k)⟩
    letI : SmoothOfRelativeDimension 2 (W ↘ Spec (.of k)) :=
      hT.smoothOfRelativeDimension (Y ↘ Spec (.of k))
    TauCeti.IsPrimitive (Additive.ofMul (LineBundleClass.mk (W.canonicalBundle k 2))) := by
  rw [← picardMarking_canonicalClass k hT, LinearEquiv.isPrimitive_iff]
  apply TauCeti.isPrimitive_def.mpr
  exact ⟨(LinearMap.proj (R := ℤ) (⟨0, hn⟩ : Fin n)).comp (LinearMap.snd _ _ _), rfl⟩

end TauCeti.AlgebraicGeometry.BlowupTower
