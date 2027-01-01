/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Torus.Extension
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Transition
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Chart
public import TauCeti.AlgebraicGeometry.VectorBundle.GenericFiber.Basic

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

variable (n : ℤ)
local notation "gen(" i ")" =>
  chartGenerator n (coord R i) (coord_mem R i) T (inf_basicOpen_coord_le R i)

/-- A map from a twist to a quasicoherent sheaf with injective chart
restrictions is determined by one generator over the torus. -/
theorem hom_ext_twistingSheaf_torus {N : (projectiveLine R).Modules} [N.IsQuasicoherent]
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (i : Fin 2) {f g : 𝒪(n) ⟶ N} (h : f.app T gen(i) = g.app T gen(i)) : f = g := by
  have hL : isFiniteLocallyFree P 𝒪(n) :=
    Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance
  have := hL.2
  have hex := (existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange R (M := 𝒪(n)) hn (g.appₗ T)).mpr
    (by
      rintro j _ ⟨x, rfl⟩
      refine ⟨g.app D(j) x, ?_⟩
      rw [Hom.appₗ_apply, Hom.naturality_apply])
  refine hex.unique ?_ rfl
  apply LinearMap.ext
  intro z
  obtain ⟨r, rfl⟩ := (chartSectionsLinearEquiv n _ (coord_mem R i) T
    (inf_basicOpen_coord_le R i)).surjective z
  rw [chartSectionsLinearEquiv_apply, _root_.map_smul, _root_.map_smul,
    Hom.appₗ_apply, Hom.appₗ_apply, h]

/-- Two identifications with a twist agree if they carry one and the same
section to a standard generator over the torus. -/
theorem iso_eq_of_app_eq_chartGenerator {M : (projectiveLine R).Modules} {f g : M ≅ 𝒪(n)}
    (i : Fin 2) (z : Γ(M, T)) (hf : f.hom.app T z = gen(i)) (hg : g.hom.app T z = gen(i)) :
    f = g := by
  have hL : isFiniteLocallyFree P 𝒪(n) :=
    Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance
  have := hL.2
  apply Iso.ext
  apply (cancel_epi f.inv).mp
  apply hom_ext_twistingSheaf_torus R n
    (injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree R hL) i
  rw [Hom.comp_app, Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← hf, Iso.modules_hom_inv_id_app_apply, hf, hg]

open FiniteLocallyFreeSheaf

local notation "E" => (ObjectProperty.FullSubcategory.mk 𝒪(n)
  (Scheme.isInvertible_le_isFiniteLocallyFree _ _ inferInstance) : FiniteLocallyFreeSheaf P)

/-- The nonvanishing torus generator, viewed as an element of the generic fiber. -/
theorem sectionsToGenericFiber_chartGenerator_ne_zero [IsDomain R] (i : Fin 2) :
    sectionsToGenericFiber E T gen(i) ≠ 0 := by
  apply (map_ne_zero_iff _ (sectionsToGenericFiber_injective E T)).mpr
  have he := (chartSectionsLinearEquiv n _ (coord_mem R i) T
    (inf_basicOpen_coord_le R i)).map_ne_zero_iff.mpr (one_ne_zero : (1 : Γ(P, T)) ≠ 0)
  rwa [chartSectionsLinearEquiv_apply, one_smul] at he

end TauCeti.AlgebraicGeometry.projectiveLine
