/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Evaluation
public import TauCeti.AlgebraicGeometry.LineBundle.Stalk
public import QPainleve.AlgebraicGeometry.Modules.Tensor.Stalk

/-!
# Evaluation with a line bundle as coefficient

The morphism defined by a section of `M` sends `D` to `D ⊗ M`. Composing a
local Ext class into `D` with this morphism defines evaluation without a
choice of frame. When `D` is invertible, trivializing its stalk identifies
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

/-- Compose an extension class into `D` with the stalk of the morphism
`D ⟶ D ⊗ M` defined by a global section of `M`. -/
def residueExtTensorEvaluation : Γ(M, ⊤) →ₗ[k] residueExt k p (D ⊗ M) d :=
  let e : (W →ₗ[R] T) ≃ₗ[R] Ext.{u} W T 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  ((restrictScalars (X.baseRingToStalk k p)).map
    (ofHom (η.precompOfLinear R T (add_zero d) ∘ₗ e.toLinearMap))).hom ∘ₗ
      stalkTensorWithSection k p D M

theorem residueExtTensorEvaluation_apply (s : Γ(M, ⊤)) :
    residueExtTensorEvaluation k p D M η s =
      η.comp (Ext.mk₀ (ofHom ((tensorWithSection D s).stalkₗ p))) (add_zero d) := by
  let e : (W →ₗ[R] T) ≃ₗ[R] Ext.{u} W T 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  change η.comp (e ((tensorWithSection D s).stalkₗ p)) (add_zero d) = _
  unfold e
  rw [LinearEquiv.trans_apply, Ext.linearEquiv₀_symm_apply]
  rfl

/-- Tensor evaluation is linear in the extension class. -/
def residueExtTensorEvaluationLinear (d : ℕ) :
    residueExt k p D d →ₗ[k] Γ(M, ⊤) →ₗ[k] residueExt k p (D ⊗ M) d where
  toFun ξ := residueExtTensorEvaluation k p D M ξ
  map_add' ξ ζ := by
    ext s
    erw [LinearMap.add_apply, residueExtTensorEvaluation_apply, residueExtTensorEvaluation_apply,
      residueExtTensorEvaluation_apply]
    exact Ext.add_comp (show Ext.{u} κ W d from ξ) (show Ext.{u} κ W d from ζ)
      (Ext.mk₀ (ofHom ((tensorWithSection D s).stalkₗ p))) (add_zero d)
  map_smul' c ξ := by
    ext s
    erw [LinearMap.smul_apply, residueExtTensorEvaluation_apply, residueExtTensorEvaluation_apply]
    exact Ext.smul_comp (show Ext.{u} κ W d from ξ)
      (Ext.mk₀ (ofHom ((tensorWithSection D s).stalkₗ p))) (add_zero d) (X.baseRingToStalk k p c)

@[simp] theorem residueExtTensorEvaluationLinear_apply :
    residueExtTensorEvaluationLinear k p D M d η = residueExtTensorEvaluation k p D M η := by rfl

/-- Over any frame of the coefficient stalk, tensor evaluation is
ordinary evaluation on the transported class. -/
@[simp↓] theorem residueExtEquivOfStalkEquiv_residueExtTensorEvaluation
    (e : D.presheaf.stalk p ≃ₗ[R] R) (s : Γ(M, ⊤)) :
    residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e) d
        (residueExtTensorEvaluation k p D M η s) =
      residueExtEvaluation k p M
        (TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso d η) s := by
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  let b (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ)
    (tensorStalkEquivOfLeft p D M e).toModuleIso i
  let g := ofHom ((tensorWithSection D s).stalkₗ p)
  rw [residueExtEquivOfStalkEquiv_apply, residueExtTensorEvaluation_apply,
    residueExtEvaluation_apply]
  suffices b d (η.comp (Ext.mk₀ g) (add_zero d)) =
      (a η).extSectionMap (of R (M.presheaf.stalk p)) (M.presheaf.germ ⊤ p trivial s) by
    exact this
  have he : g ≫ (tensorStalkEquivOfLeft p D M e).toModuleIso.hom =
      e.toModuleIso.hom ≫ ofHom (LinearMap.toSpanSingleton R (M.presheaf.stalk p)
        (M.presheaf.germ ⊤ p trivial s)) := by
    ext x
    exact tensorStalkEquivOfLeft_stalkₗ_tensorWithSection p D M e s x
  erw [Ext.extSectionMap_apply]
  simp only [a, b, TauCeti.extLinearEquivOfIso_apply, Iso.refl_inv, Ext.mk₀_id_comp,
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀, he]

section Fiber

variable (e : D.presheaf.stalk p ≃ₗ[(X.presheaf.stalk p)] (X.presheaf.stalk p))
  [IsRegularLocalRing (X.presheaf.stalk p)]
  (hd : ringKrullDim (X.presheaf.stalk p) = d) (hη : η ≠ 0)

/-- In a frame of the coefficient stalk, a nonzero class identifies the
fiber of the second factor with the top Ext of the tensor product. -/
def fiberEquivResidueExtTensor (e : D.presheaf.stalk p ≃ₗ[R] R)
    (hd : ringKrullDim R = d) (hη : η ≠ 0) :
    (M.presheaf.stalk p ⧸ (maximalIdeal R • ⊤ : Submodule R (M.presheaf.stalk p))) ≃ₗ[R]
      Ext.{u} κ T d :=
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  let t := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ)
    (tensorStalkEquivOfLeft p D M e).toModuleIso d
  (fiberEquivResidueExt p M (a η) hd ((map_ne_zero_iff a a.injective).mpr hη)).trans t.symm

include hd hη

@[simp] theorem fiberEquivResidueExtTensor_mk (x : M.presheaf.stalk p) :
    fiberEquivResidueExtTensor p D M η e hd hη (Submodule.Quotient.mk x) =
      (TauCeti.extLinearEquivOfIso R (Iso.refl κ)
        (tensorStalkEquivOfLeft p D M e).toModuleIso d).symm
          ((TauCeti.extLinearEquivOfIso R (Iso.refl κ) e.toModuleIso d η).extSectionMap
            (of R (M.presheaf.stalk p)) x) := by
  unfold fiberEquivResidueExtTensor
  erw [LinearEquiv.trans_apply, fiberEquivResidueExt_mk]

/-- Tensor evaluation factors through the class of the germ in the fiber. -/
theorem residueExtTensorEvaluation_eq_fiberEquivResidueExtTensor (s : Γ(M, ⊤)) :
    residueExtTensorEvaluation k p D M η s =
      fiberEquivResidueExtTensor p D M η e hd hη
        (Submodule.Quotient.mk (M.presheaf.germ ⊤ p trivial s)) := by
  have h := residueExtEquivOfStalkEquiv_residueExtTensorEvaluation k p D M η e s
  rw [residueExtEquivOfStalkEquiv_apply, residueExtEvaluation_apply] at h
  erw [fiberEquivResidueExtTensor_mk]
  exact (LinearEquiv.eq_symm_apply _).mpr h

end Fiber

/-- For an invertible coefficient sheaf at a regular point the top local
Ext is simple, so nonzero classes for tensor evaluation exist. All the
other local Ext groups vanish. -/
theorem isSimpleModule_ext_residueField_stalk_of_isInvertible
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D]
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) :
    IsSimpleModule R (Ext.{u} κ (of R (D.presheaf.stalk p)) d) ∧
    ∀ i : ℕ, i ≠ d → Subsingleton (Ext.{u} κ (of R (D.presheaf.stalk p)) i) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible D p
  let a (i : ℕ) := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso i
  refine ⟨(a d).isSimpleModule_iff.mp
    (IsRegularLocalRing.isSimpleModule_ext_residueField hd), fun i hi ↦ ?_⟩
  have := IsRegularLocalRing.subsingleton_ext_residueField_of_ne hd hi
  exact (a i).surjective.subsingleton

/-- The kernel for a line bundle coefficient still detects vanishing in
the fiber, independently of the choice of nonzero top class. -/
theorem mem_ker_residueExtTensorEvaluation_iff
    [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X D]
    [IsRegularLocalRing R] (hd : ringKrullDim R = d) (hη : η ≠ 0) (s : Γ(M, ⊤)) :
    s ∈ LinearMap.ker (residueExtTensorEvaluation k p D M η) ↔
      M.presheaf.germ ⊤ p trivial s ∈
        (maximalIdeal R • (⊤ : Submodule R (M.presheaf.stalk p))) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_stalk_of_isInvertible D p
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.symm.toModuleIso d
  let t := residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e.symm) d
  rw [LinearMap.mem_ker, ← map_eq_zero_iff t t.injective,
    residueExtEquivOfStalkEquiv_residueExtTensorEvaluation,
    ← LinearMap.mem_ker, mem_ker_residueExtEvaluation_iff k p M (a η) hd
      ((map_ne_zero_iff a a.injective).mpr hη)]

end AlgebraicGeometry.Scheme.Modules
