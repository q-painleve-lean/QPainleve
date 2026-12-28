/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Invertible
import QPainleve.CategoryTheory.Monoidal.Mod.WeightAction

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

variable {A : Y.Modules} [MonObj A] (W : Mod Y.Modules A) (j : L ⟶ A)

variable (c : 𝟙_ Y.Modules ⟶ A)

local notation "mul" => MonObj.mul (X := A)

theorem weightAction_comp_operator :
    weightAction W j ≫ operator W c =
      (λ_ L).inv ▷ W.X ≫ weightAction W ((c ⊗ₘ j) ≫ mul) := by
  rw [operator_def, weightAction, weightAction, ModObj.tensorHom_mul_smul,
    ← Category.assoc ((λ_ L).inv ▷ W.X), ← leftUnitor_tensor_inv,
    leftUnitor_inv_naturality_assoc]

theorem whiskerLeft_operator_comp_weightAction :
    L ◁ operator W c ≫ weightAction W j =
      (ρ_ L).inv ▷ W.X ≫ weightAction W ((j ⊗ₘ c) ≫ mul) := by
  rw [operator_def, weightAction, weightAction, ModObj.tensorHom_mul_smul,
    triangle_assoc_comp_right_inv_assoc, whiskerLeft_comp, Category.assoc]

/-- A commutation law in the algebra induces the same law on every
module. The scalar need not be a unit. -/
theorem weightAction_operator_of_mul_comm (r : Γ(Y, ⊤))
    (h : (c ⊗ₘ j) ≫ mul =
      (β_ _ _).hom ≫ (j ⊗ₘ c) ≫ mul ≫ A.globalSectionsSmul r) :
    (L ⊗ W.X).globalSectionsSmul r ≫ L ◁ operator W c ≫ weightAction W j =
      weightAction W j ≫ operator W c := by
  rw [whiskerLeft_operator_comp_weightAction, weightAction_comp_operator, h]
  unfold weightAction
  simp only [comp_whiskerRight, Category.assoc, globalSectionsSmul_whiskerRight,
    globalSectionsSmul_naturality_assoc]
  rw [← Category.assoc ((λ_ L).inv ▷ W.X), ← comp_whiskerRight,
    show (λ_ L).inv ≫ (β_ (𝟙_ Y.Modules) L).hom = (ρ_ L).inv by
      rw [← cancel_mono (ρ_ L).hom, Category.assoc, braiding_rightUnitor,
        Iso.inv_hom_id, Iso.inv_hom_id]]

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
