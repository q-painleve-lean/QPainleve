/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
import QPainleve.CategoryTheory.Monoidal.Mod.WeightAction
import TauCeti.CategoryTheory.Subobject.Basic

/-! # Products of homogeneous families act on subobjects -/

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

/-- Composition of subobject actions needs no invertibility assumption. -/
theorem actionImage_mul {K : Y.Modules} (k : K ⟶ A) (U : Subobject W.X) :
    actionImage W ((j ⊗ₘ k) ≫ MonObj.mul (X := A)) U =
      actionImage W j (actionImage W k U) := by
  let f := K ◁ U.arrow ≫ weightAction W k
  rw [actionImage_eq_imageSubobject, actionImage_eq_imageSubobject,
    actionImage_eq_imageSubobject, ← imageSubobject_comp_eq_of_epi
      (L ◁ factorThruImageSubobject f), ← Category.assoc (L ◁ factorThruImageSubobject f),
    ← whiskerLeft_comp]
  erw [imageSubobject_arrow_comp]
  unfold f weightAction
  rw [ModObj.tensorHom_mul_smul, associator_naturality_right_assoc,
    imageSubobject_comp_eq_of_epi]
  simp only [whiskerLeft_comp, Category.assoc]

/-- On a single section this is the ordinary direct image under its operator. -/
theorem actionImage_section (c : 𝟙_ Y.Modules ⟶ A) (U : Subobject W.X) :
    actionImage W c U = (Subobject.exists (operator W c)).obj U := by
  rw [actionImage_eq_imageSubobject, Subobject.exists_eq_imageSubobject, operator_def,
    leftUnitor_inv_naturality_assoc, imageSubobject_comp_eq_of_epi (λ_ _).inv]

/-- The unit of the algebra fixes each subobject. -/
@[simp] theorem actionImage_one (U : Subobject W.X) :
    actionImage W (MonObj.one (X := A)) U = U := by
  rw [actionImage_section, operator_def]
  rw [ModObj.one_smul_self A W.X, Iso.inv_hom_id]
  exact Subobject.exists_id U

end Filtration.Action

end AlgebraicGeometry.Scheme.Modules
