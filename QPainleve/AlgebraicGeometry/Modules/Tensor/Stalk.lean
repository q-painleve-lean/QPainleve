/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Germ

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

/-- The bilinear map sending two germs to their tensor in the stalk, with
the second tensor factor supplied first. -/
def stalkTensorRight :
    M.presheaf.stalk p →ₗ[R] D.presheaf.stalk p →ₗ[R] (D ⊗ M).presheaf.stalk p :=
  (TensorProduct.mk R (D.presheaf.stalk p) (M.presheaf.stalk p)).flip.compr₂
    (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).symm.toLinearMap

@[simp] theorem tensorStalkEquiv_stalkTensorRight (x : M.presheaf.stalk p)
    (w : D.presheaf.stalk p) :
    TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p
      (stalkTensorRight p D M x w) = w ⊗ₜ[R] x := by
  exact LinearEquiv.apply_symm_apply _ _

@[simp] theorem stalkTensorRight_germ (s : Γ(M, ⊤)) :
    stalkTensorRight p D M (M.presheaf.germ ⊤ p trivial s) = (tensorWithSection D s).stalkₗ p := by
  ext w
  apply (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).injective
  rw [tensorStalkEquiv_stalkTensorRight, tensorStalkEquiv_stalkₗ_tensorWithSection]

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

/-- In a frame, tensoring by any germ scales it by the frame coordinate. -/
@[simp↓] theorem tensorStalkEquivOfLeft_stalkTensorRight (e : D.presheaf.stalk p ≃ₗ[R] R)
    (x : M.presheaf.stalk p) (w : D.presheaf.stalk p) :
    tensorStalkEquivOfLeft p D M e (stalkTensorRight p D M x w) = e w • x := by
  rw [tensorStalkEquivOfLeft_apply, tensorStalkEquiv_stalkTensorRight,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- The base-linear map sending a global section to tensoring with its germ. -/
def stalkTensorWithSection :
    Γ(M, ⊤) →ₗ[k] D.presheaf.stalk p →ₗ[R] (D ⊗ M).presheaf.stalk p :=
  ((stalkTensorRight p D M).restrictScalars k).comp (M.globalGerm k p)

@[simp] theorem stalkTensorWithSection_apply (s : Γ(M, ⊤)) :
    stalkTensorWithSection p D M k s = (tensorWithSection D s).stalkₗ p := by
  change stalkTensorRight p D M (M.globalGerm k p s) = _
  rw [globalGerm_apply, stalkTensorRight_germ]

end AlgebraicGeometry.Scheme.Modules
