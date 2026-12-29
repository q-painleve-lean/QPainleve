/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.ResidueExt.Evaluation
import QPainleve.Algebra.Category.ModuleCat.RestrictScalars
public import QPainleve.AlgebraicGeometry.Modules.Tensor.StalkSection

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

/-- Tensor evaluation is linear in the extension class. -/
def residueExtTensorEvaluationLinear (d : ℕ) :
    residueExt k p D d →ₗ[k] Γ(M, ⊤) →ₗ[k] residueExt k p (D ⊗ M) d :=
  let e : (W →ₗ[R] T) ≃ₗ[R] Ext.{u} W T 0 :=
    ModuleCat.homLinearEquiv.symm.trans Ext.linearEquiv₀.symm
  let b := Ext.bilinearCompOfLinear R κ W T d 0 d (add_zero d)
  LinearMap.lcomp k _ (stalkTensorWithSection p D M k) ∘ₗ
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
  unfold residueExtTensorEvaluation residueExtTensorEvaluationLinear
  dsimp only [LinearMap.comp_apply, LinearMap.lcomp_apply]
  erw [restrictScalarsBilinear_apply, stalkTensorWithSection_apply]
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
    exact tensorStalkEquivOfLeft_stalkTensorRight p D M e x w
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
  (IsRegularLocalRing.fiberEquivExt hd ((map_ne_zero_iff a a.injective).mpr hη)
    (of R (M.presheaf.stalk p))).trans t.symm

include hD hd hη

@[simp] theorem fiberEquivResidueExtTensor_mk (x : M.presheaf.stalk p) :
    fiberEquivResidueExtTensor p D M η hD hd hη (Submodule.Quotient.mk x) =
      η.comp (Ext.mk₀ (ofHom (stalkTensorRight p D M x))) (add_zero d) := by
  unfold fiberEquivResidueExtTensor
  erw [LinearEquiv.trans_apply, IsRegularLocalRing.fiberEquivExt_mk]
  exact (LinearEquiv.symm_apply_eq _).mpr
    (extLinearEquivOfIso_comp_stalkTensorRight p D M η hD.some x).symm

/-- The inverse tensor comparison recovers the fiber coordinate of a pushed class. -/
@[simp↓] theorem fiberEquivResidueExtTensor_symm_comp_stalkTensorRight
    (x : M.presheaf.stalk p) :
    (fiberEquivResidueExtTensor p D M η hD hd hη).symm
      (η.comp (Ext.mk₀ (ofHom (stalkTensorRight p D M x))) (add_zero d)) =
        Submodule.Quotient.mk x :=
  (LinearEquiv.symm_apply_eq _).mpr (fiberEquivResidueExtTensor_mk p D M η hD hd hη x).symm

/-- Tensor evaluation factors through the class of the germ in the fiber. -/
theorem residueExtTensorEvaluation_eq_fiberEquivResidueExtTensor (s : Γ(M, ⊤)) :
    residueExtTensorEvaluation k p D M η s =
      fiberEquivResidueExtTensor p D M η hD hd hη
        (Submodule.Quotient.mk (M.presheaf.germ ⊤ p trivial s)) := by
  erw [residueExtTensorEvaluation_apply, fiberEquivResidueExtTensor_mk, stalkTensorRight_germ]

/-- A rank-one coefficient stalk does not change the fiber generation test. -/
theorem surjective_residueExtTensorEvaluation
    (hv : Function.Surjective (X.Γevaluation p))
    (hs : (Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial))).map
      (Submodule.mkQ (maximalIdeal R • ⊤ : Submodule R (M.presheaf.stalk p))) = ⊤) :
    Function.Surjective (residueExtTensorEvaluation k p D M η) := by
  obtain ⟨e⟩ := hD
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  let t := residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e) d
  apply (EquivLike.comp_surjective _ t).mp
  simp only [Function.comp_def, t, residueExtEquivOfStalkEquiv_residueExtTensorEvaluation]
  exact surjective_residueExtEvaluation k p M (a η) hd
    ((map_ne_zero_iff a a.injective).mpr hη) hv hs

/-- At a finite stalk, tensor evaluation detects generation by global germs. -/
theorem span_germ_eq_top_of_surjective_residueExtTensorEvaluation
    [Module.Finite R (M.presheaf.stalk p)]
    (hs : Function.Surjective (residueExtTensorEvaluation k p D M η)) :
    Submodule.span R (Set.range (M.presheaf.germ ⊤ p trivial)) = ⊤ := by
  obtain ⟨e⟩ := hD
  let a := TauCeti.extLinearEquivOfIso.{u} R (Iso.refl κ) e.toModuleIso d
  apply span_germ_eq_top_of_surjective_residueExtEvaluation k p M (a η) hd
    ((map_ne_zero_iff a a.injective).mpr hη)
  have ht := (residueExtEquivOfStalkEquiv k p (tensorStalkEquivOfLeft p D M e) d).surjective
  simpa only [Function.comp_def, residueExtEquivOfStalkEquiv_residueExtTensorEvaluation, a]
    using ht.comp hs

end Fiber

/-- The kernel for a coefficient stalk free of rank one detects vanishing in
the fiber, independently of the choice of nonzero top class. -/
@[simp↓] theorem mem_ker_residueExtTensorEvaluation_iff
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
