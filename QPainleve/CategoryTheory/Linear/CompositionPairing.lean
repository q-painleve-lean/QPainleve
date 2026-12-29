/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
import TauCeti.Logic.Function.Basic

/-! # The trace pairing on a pair of composable morphisms -/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Linear

variable {C : Type*} [Category* C] [Preadditive C]
    {k : Type*} [CommSemiring k] [Linear k C] {P Q X Y : C}
    (τ : Module.Dual k (P ⟶ Q))

/-- Pair `X ⟶ Q` with `P ⟶ X` by taking the trace of the composite. -/
def compPairing (X : C) : (X ⟶ Q) →ₗ[k] Module.Dual k (P ⟶ X) :=
  (comp (S := k) P X Q).flip.compr₂ₛₗ τ

@[simp] theorem compPairing_apply (f : X ⟶ Q) (g : P ⟶ X) :
    compPairing τ X f g = τ (g ≫ f) := by rfl

/-- Naturality in the middle object of the pairing. -/
@[simp] theorem compPairing_comp (u : X ⟶ Y) (f : Y ⟶ Q) :
    compPairing τ X (u ≫ f) = (rightComp k P u).dualMap (compPairing τ Y f) := by
  ext g
  exact congrArg τ (Category.assoc g u f).symm

/-- A retract inherits the trace duality of the larger object. -/
theorem bijective_compPairing_of_retract (r : Retract X Y)
    (h : Function.Bijective (compPairing τ Y)) : Function.Bijective (compPairing τ X) := by
  refine Function.bijective_of_retract (a := fun f ↦ r.r ≫ f) (c := fun f ↦ r.i ≫ f)
    (b := (rightComp k P r.r).dualMap) (d := (rightComp k P r.i).dualMap)
    h (compPairing_comp τ r.r) (compPairing_comp τ r.i) (fun f ↦ by simp) ?_
  intro l
  ext g
  change l ((g ≫ r.i) ≫ r.r) = l g
  simp

end CategoryTheory.Linear
