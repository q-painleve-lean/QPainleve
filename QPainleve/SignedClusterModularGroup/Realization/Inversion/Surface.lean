/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.SurfacePair.Classes
public import QPainleve.Geometry.Toric.CharacterTorus.Scheme
public import QPainleve.SignedClusterModularGroup.Realization.Surface

/-!
# Inversion of a marked surface

Inversion reverses the numbering and inverts the evaluation coordinates.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u v

namespace QPainleve.SignedClusterModularGroup

variable {k : Type u} [Field k] [IsSepClosed k] {n : ℕ} [NeZero n]
  {L : Type v} [AddCommGroup L] {B : LinearMap.BilinForm ℤ L}

namespace MarkedSurface

variable {ι : Type u}
  (M : MarkedSurface k n B (QPainleve.CharacterTorus.scheme k (ι →₀ ℤ)))

local notation "invX" => QPainleve.CharacterTorus.map k
  (AddEquiv.toAddMonoidHom (AddEquiv.neg (ι →₀ ℤ)))

/-- Read the same marked pair with the opposite boundary orientation and all
independent X coordinates inverted. The underlying pair is definitionally the
same so its Picard classes and rational maps have the same source. -/
@[expose]
def invert : MarkedSurface k n B (QPainleve.CharacterTorus.scheme k (ι →₀ ℤ)) :=
  { M.compEvaluation invX with cycle := M.cycle.reverse }

@[simp]
theorem invert_pair : M.invert.pair = M.pair := (rfl)

@[simp]
theorem invert_evaluation :
    M.invert.evaluation = M.evaluation.compHom invX := (rfl)

@[simp]
theorem invert_picardMarking (a : L) :
    M.invert.picardMarking a = M.picardMarking a := by
  rw [MarkedPair.picardMarking_apply, MarkedPair.picardMarking_apply]
  rfl

@[simp]
theorem invert_cycle :
    M.invert.cycle = M.cycle.reverse := (rfl)

/-- Reversal fixes the origin and negates the label of each boundary prime. -/
@[simp] theorem invert_boundaryPrime (j : ZMod n) :
    M.invert.boundaryPrime j = M.boundaryPrime (-j) := by
  apply Subtype.ext
  rw [M.invert.coe_boundaryPrime, M.coe_boundaryPrime]
  exact congrArg M.pair.hom.left (M.cycle.reverse_componentGenericPoint j)

/-- Inversion reindexes the marked classes by the same reflection as the primes. -/
@[simp] theorem invert_boundaryClass (j : ZMod n) :
    M.invert.boundaryClass j = M.boundaryClass (-j) := by
  apply M.picardMarking.injective
  rw [← M.invert_picardMarking, M.invert.picardMarking_boundaryClass,
    M.picardMarking_boundaryClass, M.invert_boundaryPrime]
  rfl

/-- Reversing the cycle and inverting the evaluation twice restores the marked surface. -/
@[simp] theorem invert_invert : M.invert.invert = M := by
  have h : invX ≫ invX = 𝟙 _ := by
    rw [← QPainleve.CharacterTorus.map_comp, ← QPainleve.CharacterTorus.map_id]
    congr 1
    ext x
    exact neg_neg _
  simp only [invert, compEvaluation, withEvaluation,
    Scheme.RationalMap.compHom_compHom, h, Scheme.RationalMap.compHom_id]
  exact congrArg (fun c ↦ { M with cycle := c }) M.cycle.reverse_reverse

end MarkedSurface

end QPainleve.SignedClusterModularGroup
