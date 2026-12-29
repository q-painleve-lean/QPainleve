/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Linear.FullyFaithful
public import Mathlib.CategoryTheory.Shift.Basic

/-! # Linear transport between shifted morphism spaces -/

public noncomputable section

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C] {A : Type*} [AddGroup A] [HasShift C A]
  (k : Type*) [Semiring k] [Linear k C] (X Y : C)
  (i j n : A) (h : i + j = n) [(shiftFunctor C j).Additive] [(shiftFunctor C j).Linear k]

/-- Shift the source by `j`, adding `j` to the degree of the target as well. -/
def homShiftSourceEquiv : (X ⟶ Y⟦i⟧) ≃ₗ[k] (X⟦j⟧ ⟶ Y⟦n⟧) :=
  ((shiftFunctor C j).homLinearEquiv k X (Y⟦i⟧)).trans
    (LinearEquiv.ofBijective (rightComp k _ ((shiftFunctorAdd' C i j n h).app Y).inv)
      ((shiftFunctorAdd' C i j n h).app Y).symm.homToEquiv.bijective)

@[simp] theorem homShiftSourceEquiv_apply (f : X ⟶ Y⟦i⟧) :
    homShiftSourceEquiv k X Y i j n h f =
      f⟦j⟧' ≫ ((shiftFunctorAdd' C i j n h).app Y).inv := by
  simp [homShiftSourceEquiv, rightComp]

@[simp] theorem homShiftSourceEquiv_symm_apply (f : X⟦j⟧ ⟶ Y⟦n⟧) :
    (homShiftSourceEquiv k X Y i j n h).symm f =
      (shiftFunctor C j).preimage (f ≫ ((shiftFunctorAdd' C i j n h).app Y).hom) := by
  apply (homShiftSourceEquiv k X Y i j n h).injective
  simp

end CategoryTheory.Linear
