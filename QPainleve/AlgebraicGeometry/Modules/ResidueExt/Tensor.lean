/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Evaluation
import QPainleve.Algebra.Category.ModuleCat.RestrictScalars
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk

/-!
# Tensor evaluation on stalks

The morphism defined by a section of `M` sends `D` to `D ⊗ M`. Composing a
local Ext class into `D` with this morphism defines evaluation without a
choice of frame. When the stalk of `D` is free of rank one, a trivialization identifies
the evaluation with the untwisted one.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
  (p : X) (D M : X.Modules)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (of R (R ⧸ maximalIdeal R))

variable {d : ℕ} (η : Ext.{u}
  (of (X.presheaf.stalk p) (X.presheaf.stalk p ⧸ maximalIdeal (X.presheaf.stalk p)))
  (of (X.presheaf.stalk p) (D.presheaf.stalk p)) d)

local notation "W" => (of R (D.presheaf.stalk p))
local notation "T" => (of R (TopCat.Presheaf.stalk (presheaf (D ⊗ M)) p : Ab))

private def stalkTensorWithSection :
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

/-- Tensor evaluation is linear in the extension class. -/
def residueExtTensorEvaluationLinear (d : ℕ) :
    residueExt k p D d →ₗ[k] Γ(M, ⊤) →ₗ[k] residueExt k p (D ⊗ M) d :=
  let e : (W →ₗ[R] T) ≃ₗ[R] Ext.{u} W T 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  let b := Ext.bilinearCompOfLinear R κ W T d 0 d (add_zero d)
  LinearMap.lcomp k _ (stalkTensorWithSection k p D M) ∘ₗ
    restrictScalarsBilinear (X.baseRingToStalk k p) (b.compl₂ e.toLinearMap)

/-- Compose an extension class into `D` with the stalk of the morphism
`D ⟶ D ⊗ M` defined by a global section of `M`. -/
def residueExtTensorEvaluation : Γ(M, ⊤) →ₗ[k] residueExt k p (D ⊗ M) d :=
  residueExtTensorEvaluationLinear k p D M d η

theorem residueExtTensorEvaluation_apply (s : Γ(M, ⊤)) :
    residueExtTensorEvaluation k p D M η s =
      η.comp (Ext.mk₀ (ofHom ((tensorWithSection D s).stalkₗ p))) (add_zero d) := by
  let e : (W →ₗ[R] T) ≃ₗ[R] Ext.{u} W T 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  change η.comp (e ((tensorWithSection D s).stalkₗ p)) (add_zero d) = _
  unfold e
  rw [LinearEquiv.trans_apply, Ext.linearEquiv₀_symm_apply]
  rfl

@[simp] theorem residueExtTensorEvaluationLinear_apply :
    residueExtTensorEvaluationLinear k p D M d η = residueExtTensorEvaluation k p D M η := by rfl

/-- Trivializing the coefficient stalk transports tensoring with a germ
to ordinary evaluation at that germ. -/
theorem extLinearEquivOfIso_comp_stalkTensorRight (e : D.presheaf.stalk p ≃ₗ[R] R)
    (x : M.presheaf.stalk p) :
    TauCeti.extLinearEquivOfIso R (Iso.refl κ) (tensorStalkEquivOfLeft p D M e).toModuleIso d
      (η.comp (Ext.mk₀ (ofHom (stalkTensorRight p D M x))) (add_zero d)) =
      (TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso d η).extSectionMap
        (of R (M.presheaf.stalk p)) x := by
  have he : ofHom (stalkTensorRight p D M x) ≫ (tensorStalkEquivOfLeft p D M e).toModuleIso.hom =
      e.toModuleIso.hom ≫ ofHom (LinearMap.toSpanSingleton R (M.presheaf.stalk p) x) := by
    ext w
    change tensorStalkEquivOfLeft p D M e (stalkTensorRight p D M x w) = e w • x
    rw [tensorStalkEquivOfLeft_apply, tensorStalkEquiv_stalkTensorRight, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, TensorProduct.lid_tmul]
  erw [Ext.extSectionMap_apply]
  simp only [TauCeti.extLinearEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he]

/-- Over any frame of the coefficient stalk, tensor evaluation is
ordinary evaluation on the transported class. -/
@[simp↓] theorem residueExtEquivOfStalkEquiv_residueExtTensorEvaluation
    (e : D.presheaf.stalk p ≃ₗ[R] R) (s : Γ(M, ⊤)) :
    residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e) d
        (residueExtTensorEvaluation k p D M η s) =
      residueExtEvaluation k p M
        (TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso d η) s := by
  rw [residueExtEquivOfStalkEquiv_apply, residueExtTensorEvaluation_apply,
    residueExtEvaluation_apply]
  have h := extLinearEquivOfIso_comp_stalkTensorRight p D M η e (M.presheaf.germ ⊤ p trivial s)
  rw [stalkTensorRight_germ] at h
  exact h

section Fiber

variable (hD : Nonempty (D.presheaf.stalk p ≃ₗ[(X.presheaf.stalk p)] (X.presheaf.stalk p)))
  [IsRegularLocalRing (X.presheaf.stalk p)]
  (hd : ringKrullDim (X.presheaf.stalk p) = d) (hη : η ≠ 0)

/-- For a coefficient stalk free of rank one, the nonzero top class identifies the
fiber of the second factor with the top Ext of the tensor product. -/
def fiberEquivResidueExtTensor (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    (hd : ringKrullDim R = d) (hη : η ≠ 0) :
    (M.presheaf.stalk p ⧸ (maximalIdeal R • ⊤ : Submodule R (M.presheaf.stalk p))) ≃ₗ[R]
      Ext.{u} κ T d :=
  let e := hD.some
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  let t := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ)
    (tensorStalkEquivOfLeft p D M e).toModuleIso d
  (fiberEquivResidueExt p M (a η) hd ((map_ne_zero_iff a a.injective).mpr hη)).trans t.symm

include hD hd hη

@[simp] theorem fiberEquivResidueExtTensor_mk (x : M.presheaf.stalk p) :
    fiberEquivResidueExtTensor p D M η hD hd hη (Submodule.Quotient.mk x) =
      η.comp (Ext.mk₀ (ofHom (stalkTensorRight p D M x))) (add_zero d) := by
  unfold fiberEquivResidueExtTensor
  erw [LinearEquiv.trans_apply, fiberEquivResidueExt_mk]
  exact (LinearEquiv.symm_apply_eq _).mpr
    (extLinearEquivOfIso_comp_stalkTensorRight p D M η hD.some x).symm

/-- Tensor evaluation factors through the class of the germ in the fiber. -/
theorem residueExtTensorEvaluation_eq_fiberEquivResidueExtTensor (s : Γ(M, ⊤)) :
    residueExtTensorEvaluation k p D M η s =
      fiberEquivResidueExtTensor p D M η hD hd hη
        (Submodule.Quotient.mk (M.presheaf.germ ⊤ p trivial s)) := by
  erw [residueExtTensorEvaluation_apply, fiberEquivResidueExtTensor_mk, stalkTensorRight_germ]

end Fiber

/-- At a regular point where the coefficient stalk is free of rank one, the top local
Ext is simple, so nonzero classes for tensor evaluation exist. All the
other local Ext groups vanish. -/
theorem isSimpleModule_ext_residueField_stalk_of_isFreeRankOne
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} κ (of R (D.presheaf.stalk p)) d) ∧
    ∀ i : ℕ, i ≠ d → Subsingleton (Ext.{u} κ (of R (D.presheaf.stalk p)) i) := by
  obtain ⟨e⟩ := hD
  let a (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  refine ⟨(a d).isSimpleModule_iff.mpr
    (IsRegularLocalRing.isSimpleModule_ext_residueField hd), fun i hi ↦ ?_⟩
  have := IsRegularLocalRing.subsingleton_ext_residueField_of_ne hd hi
  exact (a i).injective.subsingleton

/-- The kernel for a coefficient stalk free of rank one detects vanishing in
the fiber, independently of the choice of nonzero top class. -/
theorem mem_ker_residueExtTensorEvaluation_iff
    (hD : Nonempty (D.presheaf.stalk p ≃ₗ[R] R))
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hη : η ≠ 0) (s : Γ(M, ⊤)) :
    s ∈ LinearMap.ker (residueExtTensorEvaluation k p D M η) ↔
      M.presheaf.germ ⊤ p trivial s ∈
        (maximalIdeal R • (⊤ : Submodule R (M.presheaf.stalk p))) := by
  rw [LinearMap.mem_ker, residueExtTensorEvaluation_eq_fiberEquivResidueExtTensor
    k p D M η hD hd hη]
  exact (map_eq_zero_iff _ (fiberEquivResidueExtTensor p D M η hD hd hη).injective).trans
    (Submodule.Quotient.mk_eq_zero _)

end AlgebraicGeometry.Scheme.Modules
