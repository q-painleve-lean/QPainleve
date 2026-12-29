/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.Sections
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk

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

/-- Tensor with a fixed germ in the second factor. -/
def stalkTensorRight (x : M.presheaf.stalk p) :
    D.presheaf.stalk p →ₗ[R] (D ⊗ M).presheaf.stalk p :=
  (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).symm.toLinearMap ∘ₗ
    (TensorProduct.mk R (D.presheaf.stalk p) (M.presheaf.stalk p)).flip x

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

/-- In a frame, tensoring by a section scales its germ by the frame coordinate. -/
@[simp↓] theorem tensorStalkEquivOfLeft_stalkₗ_tensorWithSection (e : D.presheaf.stalk p ≃ₗ[R] R)
    (s : Γ(M, ⊤)) (x : D.presheaf.stalk p) :
    tensorStalkEquivOfLeft p D M e ((tensorWithSection D s).stalkₗ p x) =
      e x • M.presheaf.germ ⊤ p trivial s := by
  rw [tensorStalkEquivOfLeft_apply, tensorStalkEquiv_stalkₗ_tensorWithSection,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply, TensorProduct.lid_tmul]

section

open ModuleCat

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

local notation "W" => (of R (D.presheaf.stalk p))
local notation "T" => (of R (TopCat.Presheaf.stalk (presheaf (D ⊗ M)) p : Ab))

/-- The base-linear map sending a global section to tensoring with its germ. -/
def stalkTensorWithSection :
    Γ(M, ⊤) →ₗ[k] (restrictScalars (X.baseRingToStalk k p)).obj (of R (W →ₗ[R] T)) where
  toFun s := (tensorWithSection D s).stalkₗ p
  map_add' s t := by
    erw [tensorWithSection_add, Hom.stalkₗ_add]
    rfl
  map_smul' c s := by
    have hc : (tensorWithSection D (c • s)).stalkₗ p =
        X.baseRingToStalk k p c • (tensorWithSection D s).stalkₗ p := by
      ext x
      change (tensorWithSection D (c • s)).stalkₗ p x =
        X.baseRingToStalk k p c • (tensorWithSection D s).stalkₗ p x
      apply (TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).injective
      erw [(TauCeti.SheafOfModules.tensorStalkEquivMonoidal X.sheaf D M p).map_smul,
        tensorStalkEquiv_stalkₗ_tensorWithSection,
        tensorStalkEquiv_stalkₗ_tensorWithSection, base_smul_globalSections,
        germ_smul M p ⊤ trivial,
        Scheme.baseRingToStalk_apply, TensorProduct.tmul_smul]
      rfl
    exact hc

@[simp] theorem stalkTensorWithSection_apply (s : Γ(M, ⊤)) :
    stalkTensorWithSection p D M k s = (tensorWithSection D s).stalkₗ p := by rfl

end

end AlgebraicGeometry.Scheme.Modules
