/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Transition
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Chart

/-! # Chart images and twists at zero and infinity -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "T" => D(0) ⊓ D(1)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "X" => affineCoordinateUnit R (V := T) inf_le_left inf_le_right

open Proj.twistingSheaf

variable (M : (projectiveLine R).Modules) (a b : ℤ)
local notation "e(" i ")" =>
  chartGenerator (a + b) (coord R i) (coord_mem R i) T (inf_basicOpen_coord_le R i)

/-- Twisting preserves and reflects injectivity of restriction from either
chart to the torus, for an arbitrary module. -/
theorem injective_restrict_inf_basicOpen_coord_tensor_twistingSheaf_iff (n : ℤ) (i : Fin 2) :
    Function.Injective
      ((M ⊗ 𝒪(n)).presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) ↔
    Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) := by
  rw [← EquivLike.injective_comp (chartTensorEquiv M n (coord R i) (coord_mem R i) le_rfl),
    ← EquivLike.comp_injective _ (chartTensorEquiv M n (coord R i) (coord_mem R i)
      (inf_basicOpen_coord_le R i))]
  apply iff_of_eq
  congr 1
  funext x
  rw [Function.comp_apply, Function.comp_apply, chartTensorEquiv_apply, chartTensorEquiv_apply,
    Scheme.Modules.map_tmulRight, res_chartGenerator]

/-- Identify the twist at zero and infinity with the original module
on the torus. The standard generators become `X ^ (-a)` and `X ^ b`. -/
noncomputable def untwistOnTorus :
    Γ(M ⊗ 𝒪(a + b), T) ≃ₗ[Γ(P, T)] Γ(M, T) :=
  (chartTensorEquiv M (a + b) (coord R 0) (coord_mem R 0) inf_le_left).symm.trans
    (LinearEquiv.smulOfUnit (X ^ (-a)))

@[simp] theorem untwistOnTorus_tmulRight_zero (x : Γ(M, T)) :
    untwistOnTorus R M a b (M.tmulRight e(0) x) = (X ^ (-a)) • x := by
  rw [untwistOnTorus, LinearEquiv.trans_apply, chartTensorEquiv_symm_tmulRight]
  rfl

@[simp] theorem untwistOnTorus_tmulRight_one (x : Γ(M, T)) :
    untwistOnTorus R M a b (M.tmulRight e(1) x) = (X ^ b) • x := by
  rw [chartGenerator_one_eq_smul_chartGenerator_zero R (a + b) inf_le_left,
    tmulRight_smul, _root_.map_smul, untwistOnTorus_tmulRight_zero]
  change X ^ (a + b) • X ^ (-a) • x = _
  rw [← mul_smul, ← zpow_add, add_right_comm, add_neg_cancel, zero_add]

@[simp] theorem untwistOnTorus_symm_apply (x : Γ(M, T)) :
    (untwistOnTorus R M a b).symm x = M.tmulRight e(0) (X ^ a • x) := by
  rw [LinearEquiv.symm_apply_eq, untwistOnTorus_tmulRight_zero, zpow_neg, inv_smul_smul]

/-- The two chart images in the common torus acquire the indicated
powers of `X`, with opposite signs at zero and infinity. -/
theorem untwistOnTorus_image_chartRange (i : Fin 2) :
    untwistOnTorus R M a b '' chartRange R (M ⊗ 𝒪(a + b)) i =
      (fun x ↦ X ^ (if i = 0 then -a else b) • x) '' chartRange R M i := by
  let e := chartTensorEquiv M (a + b) (coord R i) (coord_mem R i) (inf_basicOpen_coord_le R i)
  have he : e '' chartRange R M i = chartRange R (M ⊗ 𝒪(a + b)) i :=
    chartTensorEquiv_image_range M (a + b) (coord R i) (coord_mem R i) le_rfl
      (inf_basicOpen_coord_le R i)
  rw [← he, Set.image_image]
  congr 1
  funext x
  dsimp only [e]
  rw [chartTensorEquiv_apply]
  fin_cases i
  · exact untwistOnTorus_tmulRight_zero R M a b x
  · exact untwistOnTorus_tmulRight_one R M a b x

end TauCeti.AlgebraicGeometry.projectiveLine
