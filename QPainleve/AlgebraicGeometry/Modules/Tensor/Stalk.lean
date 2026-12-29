/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections

/-! # Tensoring by a section on stalks -/

public noncomputable section

open CategoryTheory MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X) (D M : X.Modules)

local notation "R" => (X.presheaf.stalk p)

/-- Tensoring by a section acts on stalks by tensoring with its germ. -/
@[simp↓] theorem tensorStalkEquiv_stalkₗ_tensorWithSection (s : Γ(M, ⊤)) (x : D.presheaf.stalk p) :
    TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p
        ((tensorWithSection D s).stalkₗ p x) =
      x ⊗ₜ[R] M.presheaf.germ ⊤ p trivial s := by
  obtain ⟨U, hp, t, rfl⟩ := D.presheaf.exists_germ_eq x
  rw [Hom.stalkₗ_germ, tensorWithSection_app_apply, tensorStalkEquiv_germ_tmulRight,
    M.presheaf.germ_res_apply U.leTop p hp s]

/-- Trivializing the first factor of a tensor product at one stalk
identifies the tensor product stalk with the second factor. -/
def tensorStalkEquivOfLeft (e : D.presheaf.stalk p ≃ₗ[R] R) :
    (D ⊗ M).presheaf.stalk p ≃ₗ[R] M.presheaf.stalk p :=
  TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p ≪≫ₗ
    TensorProduct.congr e (LinearEquiv.refl R (M.presheaf.stalk p)) ≪≫ₗ
    TensorProduct.lid R (M.presheaf.stalk p)

/-- Compute the trivialization in tensor product coordinates. -/
theorem tensorStalkEquivOfLeft_apply (e : D.presheaf.stalk p ≃ₗ[R] R)
    (z : (D ⊗ M).presheaf.stalk p) :
    tensorStalkEquivOfLeft p D M e z = TensorProduct.lid R (M.presheaf.stalk p)
      (TensorProduct.congr e (LinearEquiv.refl R (M.presheaf.stalk p))
        (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p z)) := by rfl

/-- In a frame, tensoring by a section scales its germ by the frame coordinate. -/
@[simp↓] theorem tensorStalkEquivOfLeft_stalkₗ_tensorWithSection (e : D.presheaf.stalk p ≃ₗ[R] R)
    (s : Γ(M, ⊤)) (x : D.presheaf.stalk p) :
    tensorStalkEquivOfLeft p D M e ((tensorWithSection D s).stalkₗ p x) =
      e x • M.presheaf.germ ⊤ p trivial s := by
  rw [tensorStalkEquivOfLeft_apply, tensorStalkEquiv_stalkₗ_tensorWithSection,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]

end AlgebraicGeometry.Scheme.Modules
