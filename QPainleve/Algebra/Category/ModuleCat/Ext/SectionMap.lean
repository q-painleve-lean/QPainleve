/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.RingTheory.Ideal.Operations

import TauCeti.Algebra.Category.ModuleCat.SpanSingleton

/-!
# Pushing Ext classes along sections

Pushing a class with coefficients in the base ring along a section of a module gives
a natural map from the module to Ext with coefficients in that module.
-/

public section

open CategoryTheory CategoryTheory.Abelian Pointwise

universe u

open ModuleCat

namespace CategoryTheory.Abelian.Ext

noncomputable section

variable {R : Type u} [CommRing R] {M X Y : ModuleCat.{u} R} {n : ℕ}

/-- Push an Ext class with coefficients in the ring along a section of a module. -/
def extSectionMap (η : Ext.{u} M (of R R) n) (X : ModuleCat.{u} R) :
    X →ₗ[R] Ext.{u} M X n :=
  η.precompOfLinear R X (add_zero n) ∘ₗ
    ((homSelfLinearEquiv R X).symm.trans Ext.linearEquiv₀.symm).toLinearMap

/-- Transfer a surjectivity and kernel calculation for precomposition in
degree zero to the section map of any class with coefficients in the ring. -/
theorem surjective_extSectionMap_and_ker_eq_of_precompOfLinear
    (η : Ext.{u} M (of R R) n) {I : Ideal R} {j : ℕ} {hj : n + 0 = j}
    (hs : Function.Surjective (η.precompOfLinear R X hj))
    (hk : LinearMap.ker (η.precompOfLinear R X hj) = I • ⊤) :
    Function.Surjective (η.extSectionMap X) ∧ LinearMap.ker (η.extSectionMap X) = I • ⊤ := by
  obtain rfl : j = n := hj.symm.trans (add_zero n)
  let e : X ≃ₗ[R] Ext.{u} (of R R) X 0 :=
    (homSelfLinearEquiv R X).symm.trans Ext.linearEquiv₀.symm
  rw [extSectionMap, LinearMap.ker_comp, hk,
    Submodule.comap_smul_top_of_surjective _ _ e.surjective, LinearEquiv.ker, sup_bot_eq]
  exact ⟨hs.comp e.surjective, rfl⟩

/-- An element gives the coefficient map sending one to that element. -/
theorem extSectionMap_apply (η : Ext.{u} M (of R R) n) (X : ModuleCat.{u} R) (x : X) :
    extSectionMap η X x =
      η.comp (Ext.mk₀ (ofHom (LinearMap.toSpanSingleton R X x))) (add_zero n) := by
  simp [extSectionMap, Ext.precompOfLinear]

/-- Recover composition with any coefficient map from its value at one. -/
@[simp]
theorem extSectionMap_hom_one (η : Ext.{u} M (of R R) n) (g : of R R ⟶ X) :
    extSectionMap η X (g.hom 1) = η.comp (Ext.mk₀ g) (add_zero n) := by
  rw [← homSelfLinearEquiv_apply (S := R) g, extSectionMap, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Ext.linearEquiv₀_symm_apply]
  rfl

/-- Pushing along the unit section leaves the class unchanged. -/
theorem extSectionMap_one (η : Ext.{u} M (of R R) n) :
    extSectionMap η (of R R) 1 = η := by
  simpa using extSectionMap_hom_one η (𝟙 (of R R))

/-- The section map commutes with changes of coefficients. -/
@[simp↓]
theorem extSectionMap_comp_mk₀ (η : Ext.{u} M (of R R) n) (f : X ⟶ Y) (x : X) :
    (extSectionMap η X x).comp (Ext.mk₀ f) (add_zero n) = extSectionMap η Y (f.hom x) := by
  simp [extSectionMap_apply, Ext.comp_assoc_of_second_deg_zero, ofHom_toSpanSingleton_comp]

/-- Scaling the class scales the section map. -/
@[simp]
theorem extSectionMap_smul (η : Ext.{u} M (of R R) n) (X : ModuleCat.{u} R) (r : R) :
    extSectionMap (r • η) X = r • extSectionMap η X := by
  ext
  simp [extSectionMap_apply, Ext.smul_comp]

/-- With coefficients in the base ring, pushing a class along a scalar
is scalar multiplication on Ext. -/
@[simp↓]
theorem extSectionMap_self (η : Ext.{u} M (of R R) n) (r : R) :
    extSectionMap η (of R R) r = r • η := by
  have hs := map_smul (extSectionMap η (of R R)) r (1 : R)
  rw [smul_eq_mul, mul_one] at hs
  exact hs.trans (congrArg (r • ·) (extSectionMap_one η))

end

end CategoryTheory.Abelian.Ext
