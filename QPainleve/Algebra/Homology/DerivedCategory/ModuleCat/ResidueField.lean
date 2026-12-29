/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator
import TauCeti.CategoryTheory.Linear.FullyFaithful

/-! # Derived maps from and to the residue field of a local ring -/

public section

open CategoryTheory IsLocalRing ModuleCat DerivedCategory
open scoped ModuleCat.Algebra

universe u w

namespace IsLocalRing

variable {R : Type u} [CommRing R] [IsLocalRing R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)]

local notation "κ" => ResidueField R
local notation "F" => singleFunctor (ModuleCat R) (0 : ℤ)
local notation "P" => (Functor.obj F (of R κ))
local notation "B" => (Functor.obj F (of R R))

/-- The maximal ideal kills every map out of the residue field in degree zero. -/
theorem _root_.DerivedCategory.maximalIdeal_smul_hom_eq_zero (X : DerivedCategory (ModuleCat.{u} R))
    (r : R) (hr : r ∈ maximalIdeal R) (f : P ⟶ X) : r • f = 0 := by
  have he : r • 𝟙 (of R κ) = 0 := by
    ext x
    change r • (x : κ) = 0
    rw [Algebra.smul_def]
    change residue R r * x = 0
    rw [(residue_eq_zero_iff r).mpr hr, zero_mul]
  have hid : r • 𝟙 P = 0 := by
    simpa using congrArg (singleFunctor (ModuleCat R) 0).map he
  rw [← Category.id_comp f, ← Linear.smul_comp, hid, Limits.zero_comp]

/-- Undo a common shift and evaluate a map from the regular module at one. -/
noncomputable def regularModuleShiftHomEquiv (k : Type*) [CommRing k] [Algebra k R]
    (d : ℤ) : ((B)⟦d⟧ ⟶ (P)⟦d⟧) ≃ₗ[k] κ := by
  -- Evaluation uses restriction along the algebra map on the bundled module.
  -- Compare that action with the native scalar action on the residue field.
  let b₁ : (B ⟶ P) ≃ₗ[k] κ := by
    let e₀ := TauCeti.homSingleSelfEquiv k R (of R κ) 0
    let a₀ : (B ⟶ P) ≃+ κ := by
      let : Module k (of R κ) := ModuleCat.Algebra.instModuleCarrier
      exact e₀.toAddEquiv
    refine { toAddEquiv := a₀, map_smul' := fun c f ↦ ?_ }
    have hc (x : κ) := IsScalarTower.algebraMap_smul R c x
    let : Module k (of R κ) := ModuleCat.Algebra.instModuleCarrier
    exact (LinearEquiv.map_smul e₀ c f).trans (hc (e₀ f))
  exact ((shiftFunctor _ d).homLinearEquiv k B P).symm.trans b₁

variable (k : Type*) [CommRing k] [Algebra k R] (d : ℤ)

@[simp] theorem regularModuleShiftHomEquiv_map (f : of R R ⟶ of R κ) :
    regularModuleShiftHomEquiv k d (((F).map f)⟦d⟧') = f.hom 1 := by
  simp [regularModuleShiftHomEquiv]

@[simp] theorem regularModuleShiftHomEquiv_symm_apply (x : κ) :
    (regularModuleShiftHomEquiv (R := R) k d).symm x =
      ((F).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R κ x)))⟦d⟧' := by
  apply (regularModuleShiftHomEquiv (R := R) k d).injective
  rw [LinearEquiv.apply_symm_apply, regularModuleShiftHomEquiv_map]
  exact (one_smul R x).symm

end IsLocalRing
