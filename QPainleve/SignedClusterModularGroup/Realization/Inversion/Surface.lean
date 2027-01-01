/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LogCalabiYau.Marked
public import QPainleve.Geometry.Toric.Algebraic.CharacterTorus.Scheme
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
@[expose, simps! evaluation cycle]
def invert : MarkedSurface k n B (QPainleve.CharacterTorus.scheme k (ι →₀ ℤ)) :=
  ⟨M.toMarkedPair.reverse, M.evaluation.compHom invX⟩

@[simp]
theorem invert_pair : M.invert.pair = M.pair := (rfl)

@[simp]
theorem invert_picardMarking (a : L) :
    M.invert.picardMarking a = M.picardMarking a :=
  DFunLike.congr_fun M.toMarkedPair.reverse_picardMarking a

@[simp] theorem invert_boundaryPrime (j : ZMod n) :
    M.invert.boundaryPrime j = M.boundaryPrime (-j) :=
  M.toNumberedSurfacePair.reverse_boundaryPrime j

@[simp] theorem invert_boundaryClass (j : ZMod n) :
    M.invert.boundaryClass j = M.boundaryClass (-j) :=
  M.toMarkedPair.reverse_boundaryClass j

/-- Reversing the cycle and inverting the evaluation twice restores the marked surface. -/
@[simp] theorem invert_invert : M.invert.invert = M := by
  have h : invX ≫ invX = 𝟙 _ := by
    rw [← QPainleve.CharacterTorus.map_comp, ← QPainleve.CharacterTorus.map_id]
    congr 1
    ext x
    exact neg_neg _
  have he := M.evaluation.compHom_compHom invX invX
  rw [h, Scheme.RationalMap.compHom_id] at he
  refine (congrArg (fun f ↦ { M.invert.invert with evaluation := f }) he).trans ?_
  exact congrArg (fun c ↦ { M with cycle := c }) M.cycle.reverse_reverse

end MarkedSurface

end QPainleve.SignedClusterModularGroup
