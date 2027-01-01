/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.FormalChart
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
public import TauCeti.RingTheory.LaurentSeries.Basic

/-! # Twists as shifts of the two formal charts -/

public noncomputable section

open scoped PowerSeries LaurentSeries Pointwise
open AlgebraicGeometry CategoryTheory MonoidalCategory LaurentPolynomial
open TauCeti.LaurentSeries
open AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.projectiveLine

universe u

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "U" => D(0) ⊓ D(1)

attribute [local instance] Scheme.algebraOfOver

variable (M : (projectiveLine R).Modules)

variable (i : Fin 2)

local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n
local notation "X" => affineCoordinateUnit R (V := U) inf_le_left inf_le_right

/-- The parameter of the chosen chart becomes the local variable
in the Laurent expansion, including for negative powers. -/
theorem torusExpansion_T_smul (n : ℤ) (x : Γ(M, U)) :
    torusExpansion R M i (torusCoordinateAlgEquiv R i (T n) • x) =
      (unitX : R⸨X⸩ˣ) ^ n • torusExpansion R M i x := by
  let := laurentModuleAt R M i
  rw [← laurentModuleAt_smul, _root_.map_smul, ← IsScalarTower.algebraMap_smul R⸨X⸩,
    algebraMap_eq_toLaurentSeries, toLaurentSeries_T, Units.smul_def, val_unitX_zpow]

/-- Twisting by `a[0] + b[∞]` shifts the chart at zero by `-a` and
the chart at infinity by `-b`, each in its own local parameter. -/
theorem map_formalChart_untwistOnTorus (a b : ℤ) :
    (formalChart R (M ⊗ 𝒪(a + b)) i).map
      ((torusExpansionMap R i (untwistOnTorus R M a b).toLinearMap).restrictScalars R⟦X⟧) =
      (unitX : R⸨X⸩ˣ) ^ (if i = 0 then -a else -b) • formalChart R M i := by
  have he (x : Γ(M, U)) :
      torusExpansion R M i (X ^ (if i = 0 then -a else b) • x) =
        (unitX : R⸨X⸩ˣ) ^ (if i = 0 then -a else -b) • torusExpansion R M i x := by
    rw [← torusExpansion_T_smul]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simp only [ite_true, torusCoordinateAlgEquiv_zero_T, Units.smul_def]
    · simp only [one_ne_zero, ite_false, torusCoordinateAlgEquiv_one_T, neg_neg, Units.smul_def]
  rw [map_formalChart, LinearEquiv.coe_toLinearMap, untwistOnTorus_image_chartRange,
    formalChart_eq_span, Set.image_image]
  simp only [he]
  rw [← Set.image_image]
  exact (Submodule.smul_span ((unitX : R⸨X⸩ˣ) ^ (if i = 0 then -a else -b))
    (torusExpansion R M i '' chartRange R M i)).symm

end TauCeti.AlgebraicGeometry.projectiveLine
