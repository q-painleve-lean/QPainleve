/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic

/-! # Twisted commutation on the action of a weight space -/

public noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits hiding pullback
open CategoryTheory.Subobject hiding pullback
open AlgebraicGeometry.Scheme.Modules
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

namespace Filtration.Action

open CategoryTheory.Mod
  (weightAction operator weightAction_comp_operator whiskerLeft_operator_comp_weightAction)

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)

variable (c : 𝟙_ Y.Modules ⟶ A)

local notation "mul" => MonObj.mul (X := A)

/-- A commutation law in the algebra induces the same law on every
module. The scalar need not be a unit. -/
theorem weightAction_operator_of_mul_comm (r : Γ(Y, ⊤))
    (h : (c ⊗ₘ j) ≫ mul =
      (β_ _ _).hom ≫ (j ⊗ₘ c) ≫ mul ≫ A.globalSectionsSmul r) :
    (L ⊗ W.X).globalSectionsSmul r ≫ L ◁ operator W c ≫ weightAction W j =
      weightAction W j ≫ operator W c := by
  rw [whiskerLeft_operator_comp_weightAction, weightAction_comp_operator, h]
  simp only [Mod.weightAction_def]
  simp only [comp_whiskerRight, Category.assoc, globalSectionsSmul_whiskerRight,
    globalSectionsSmul_naturality_assoc]
  rw [← Category.assoc ((λ_ L).inv ▷ W.X), ← comp_whiskerRight,
    leftUnitor_inv_braiding]

/-- Commutation against an entire weight space specializes to any section. -/
theorem weightAction_operator_of_family {B : Y.Modules} (e : 𝟙_ Y.Modules ⟶ B) (k : B ⟶ A)
    (r : Γ(Y, ⊤)) (h : (k ⊗ₘ j) ≫ mul =
      (β_ _ _).hom ≫ (j ⊗ₘ k) ≫ mul ≫ A.globalSectionsSmul r) :
    (L ⊗ W.X).globalSectionsSmul r ≫ L ◁ operator W (e ≫ k) ≫ weightAction W j =
      weightAction W j ≫ operator W (e ≫ k) := by
  apply weightAction_operator_of_mul_comm
  rw [← whiskerRight_comp_tensorHom_assoc, h, BraidedCategory.braiding_naturality_left_assoc,
    whiskerLeft_comp_tensorHom_assoc]

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules
