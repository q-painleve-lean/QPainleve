/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Twist
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Quasicoherent

/-!
# Extension from the torus with prescribed orders at zero and infinity

The two tests are made on ordinary chart images before twisting.
They can use different integers, positive or negative. Neither a choice
of bases for the modules nor an integrality hypothesis on the base is needed.
-/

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

variable {M N : (projectiveLine R).Modules} [M.IsQuasicoherent] [N.IsQuasicoherent]
    (a b : ℤ)

/-- The extension from the torus with source twisted by
`a[0] + b[∞]` exists uniquely if and only if the two weighted
images land in the target chart modules. -/
theorem existsUnique_appₗ_eq_comp_untwistOnTorus_iff
    (f : Γ(M, T) →ₗ[Γ(P, T)] Γ(N, T))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : M ⊗ 𝒪(a + b) ⟶ N, φ.appₗ T = f ∘ₗ (untwistOnTorus R M a b).toLinearMap) ↔
      Set.MapsTo (fun x ↦ X ^ (-a) • f x) (chartRange R M 0) (chartRange R N 0) ∧
      Set.MapsTo (fun x ↦ X ^ b • f x) (chartRange R M 1) (chartRange R N 1) := by
  rw [existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R hn]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, ← Set.mapsTo_image_iff,
    untwistOnTorus_image_chartRange]
  simp only [Fin.forall_fin_two, ite_true, one_ne_zero, ite_false, Set.mapsTo_image_iff,
    Function.comp_def, Units.smul_def, LinearMap.map_smul]

/-- The extension is an isomorphism precisely for bijections
on both weighted chart images. -/
theorem existsUnique_iso_appₗ_eq_comp_untwistOnTorus_iff
    (f : Γ(M, T) →ₗ[Γ(P, T)] Γ(N, T))
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    (∃! φ : M ⊗ 𝒪(a + b) ≅ N, φ.hom.appₗ T = f ∘ₗ (untwistOnTorus R M a b).toLinearMap) ↔
      Set.BijOn (fun x ↦ X ^ (-a) • f x) (chartRange R M 0) (chartRange R N 0) ∧
      Set.BijOn (fun x ↦ X ^ b • f x) (chartRange R M 1) (chartRange R N 1) := by
  rw [existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange R
    (fun i ↦ (Proj.twistingSheaf.injective_map_tensor_twistingSheaf_iff M (a + b)
      (coord R i) (coord_mem R i) le_rfl (inf_basicOpen_coord_le R i)).mpr (hm i)) hn]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Set.bijOn_comp_iff (untwistOnTorus R M a b).injective.injOn, untwistOnTorus_image_chartRange]
  have hi (j : ℤ) : Function.Injective fun x : Γ(M, T) ↦ X ^ j • x := MulAction.injective _
  simp only [Fin.forall_fin_two, ite_true, one_ne_zero, ite_false,
    ← Set.bijOn_comp_iff (hi _).injOn]
  simp only [Function.comp_def, Units.smul_def, LinearMap.map_smul]

end TauCeti.AlgebraicGeometry.projectiveLine
