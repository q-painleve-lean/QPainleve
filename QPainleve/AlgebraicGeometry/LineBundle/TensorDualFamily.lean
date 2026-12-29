/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.OverDiscrete
public import TauCeti.AlgebraicGeometry.LineBundle.Monoidal

/-! # Changing the reference line of a family of line bundles -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {S : Scheme.{u}} {I : Type*} (V : I → InvertibleSheaf S)

local notation "C" => Core (InvertibleSheaf S)

/-- Tensor by the dual of the reference line in each fibre. The inverse
restores the original reference, and all line automorphisms are retained. -/
def tensorDualFamilyEquivalence : Discrete I × C ≌ Discrete I × C :=
  Equivalence.overDiscrete fun i ↦
    (tensorRightEquivalenceOfIso (V i).dualTensorUnitIso (V i).tensorDualUnitIso).core

local notation "E" => tensorDualFamilyEquivalence V

theorem tensorDualFamilyEquivalence_functor :
    (E).functor = Functor.overDiscrete fun i ↦ (tensorRight (V i).dual).core := by
  unfold tensorDualFamilyEquivalence
  rw [Equivalence.overDiscrete_functor]
  rfl

theorem tensorDualFamilyEquivalence_inverse :
    (E).inverse = Functor.overDiscrete fun i ↦ (tensorRight (V i)).core := by
  unfold tensorDualFamilyEquivalence
  rw [Equivalence.overDiscrete_inverse]
  rfl

@[simp] theorem tensorDualFamilyEquivalence_functor_obj (p : Discrete I × C) :
    (E).functor.obj p = (p.1, ⟨p.2.of ⊗ (V p.1.as).dual⟩) := by
  rw [tensorDualFamilyEquivalence_functor, Functor.overDiscrete_obj]
  rfl

@[simp] theorem tensorDualFamilyEquivalence_inverse_obj (p : Discrete I × C) :
    (E).inverse.obj p = (p.1, ⟨p.2.of ⊗ V p.1.as⟩) := by
  rw [tensorDualFamilyEquivalence_inverse, Functor.overDiscrete_obj]
  rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
