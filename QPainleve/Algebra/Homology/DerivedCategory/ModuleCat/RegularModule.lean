/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Category.ModuleCat.Abelian
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator
import TauCeti.CategoryTheory.Linear.FullyFaithful
import TauCeti.Algebra.Algebra.Tower

/-! # Evaluation at one for maps from the shifted regular module -/

public section

open CategoryTheory ModuleCat
open scoped ModuleCat.Algebra

universe u w

namespace DerivedCategory

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  (k : Type*) [CommRing k] [Algebra k R] (N : Type u) [AddCommGroup N]
  [Module R N] [mN : Module k N] [hN : IsScalarTower k R N] (d : ℤ)

local notation "F" => singleFunctor (ModuleCat R) (0 : ℤ)
local notation "P" => (Functor.obj F (of R N))
local notation "B" => (Functor.obj F (of R R))

omit [HasDerivedCategory (ModuleCat R)] in
private theorem moduleCarrier_eq :
    ModuleCat.Algebra.instModuleCarrier (M := of R N) = mN :=
  Module.ext_of_isScalarTower (S := R) _ _
    (ModuleCat.Algebra.instIsScalarTowerCarrier (M := of R N)) hN

/-- Undo a common shift and evaluate a map from the regular module at one. -/
noncomputable def regularModuleShiftHomEquiv : ((B)⟦d⟧ ⟶ (P)⟦d⟧) ≃ₗ[k] N := by
  have h := moduleCarrier_eq (R := R) k N
  exact ((shiftFunctor _ d).homLinearEquiv k B P).symm.trans
    (h ▸ TauCeti.homSingleSelfEquiv k R (of R N) 0)

@[simp] theorem regularModuleShiftHomEquiv_map (f : of R R ⟶ of R N) :
    regularModuleShiftHomEquiv k N d (((F).map f)⟦d⟧') = f.hom 1 := by
  have h := moduleCarrier_eq (R := R) k N
  subst mN
  simp [regularModuleShiftHomEquiv]

@[simp] theorem regularModuleShiftHomEquiv_symm_apply (x : N) :
    (regularModuleShiftHomEquiv (R := R) k N d).symm x =
      ((F).map (ModuleCat.ofHom (LinearMap.toSpanSingleton R N x)))⟦d⟧' := by
  apply (regularModuleShiftHomEquiv (R := R) k N d).injective
  rw [LinearEquiv.apply_symm_apply, regularModuleShiftHomEquiv_map]
  exact (one_smul R x).symm

end DerivedCategory
