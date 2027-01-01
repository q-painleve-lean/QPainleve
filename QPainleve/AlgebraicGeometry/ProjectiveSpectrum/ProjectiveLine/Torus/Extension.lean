/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import QPainleve.AlgebraicGeometry.Modules.Restriction.AffineCover
import QPainleve.AlgebraicGeometry.Modules.Restriction.BasicOpen
import TauCeti.Algebra.Regular.SMul

/-! # Extension across both ends of the projective line -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)
local notation "T" => D(0) ⊓ D(1)

/-- The common torus lies in either coordinate chart. -/
theorem inf_basicOpen_coord_le (i : Fin 2) : T ≤ D(i) := by
  fin_cases i
  · exact inf_le_left
  · exact inf_le_right

/-- The image in the torus of the sections regular on a given chart.
This subset is generally only a module over the chart ring. -/
noncomputable abbrev chartRange (M : (P).Modules) (i : Fin 2) : Set Γ(M, T) :=
  Set.range (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)

/-- On a torsion-free chart module, restricting to the torus loses no sections. -/
theorem injective_restrict_inf_basicOpen_coord (M : (P).Modules) [M.IsQuasicoherent]
    (i : Fin 2) [Module.IsTorsionFree Γ(P, D(i)) Γ(M, D(i))] :
    Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) := by
  have hr : IsRegular (affineCoordinate R i) := by
    let e := (P).presheaf.mapIso (eqToIso (image_awayι_top R i)).op
    rw [← TauCeti.isRegular_map_iff e.commRingCatIsoToRingEquiv]
    change IsRegular ((P).presheaf.map (eqToHom (image_awayι_top R i)).op _)
    rw [← chartSectionsEquiv_symm_X_eq_affineCoordinate, TauCeti.isRegular_map_iff]
    exact Polynomial.isRegular_X
  exact (M.injective_map_basicOpen_iff_isSMulRegular (isAffineOpen_basicOpen_coord R i).isCompact
    (affineCoordinate R i) _ (by rw [basicOpen_affineCoordinate, Proj.basicOpen_mul])).mpr
      hr.isSMulRegular

variable {M N : (projectiveLine R).Modules}

/-- Sections of a bundle on either chart are determined by their restriction to the torus. -/
theorem injective_restrict_inf_basicOpen_coord_of_isFiniteLocallyFree
    (hm : isFiniteLocallyFree P M) (i : Fin 2) :
    Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op) := by
  have := hm.2
  obtain ⟨_, hp⟩ := (M.isFiniteLocallyFree_iff_forall_isAffineOpen.mp hm) _
    (isAffineOpen_basicOpen_coord R i)
  exact injective_restrict_inf_basicOpen_coord R M i

/-- Injectivity on both affine charts implies global sections are
determined by their restriction to the torus. -/
theorem injective_restrict_top_torus
    (hi : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op)) :
    Function.Injective (M.presheaf.map (T).leTop.op) := by
  intro x y he
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨M.presheaf, M.isSheaf⟩ : TopCat.Sheaf AddCommGrpCat P)
    (fun i ↦ D(i)) ⊤ (fun i ↦ (D(i)).leTop) (iSup_basicOpen_coord_eq_top R).ge x y fun i ↦ ?_
  apply hi i
  rw [← M.presheaf.map_comp_apply, ← M.presheaf.map_comp_apply]
  exact he

variable [M.IsQuasicoherent] [N.IsQuasicoherent]

/-- A torus map extends uniquely exactly when it preserves both chart images.
Only the target needs injective restrictions to the torus. -/
theorem existsUnique_appₗ_inf_eq_iff_mapsTo_chartRange
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, T) →ₗ[Γ(P, T)] Γ(N, T)) :
    (∃! φ : M ⟶ N, φ.appₗ T = f) ↔
      ∀ i, Set.MapsTo f (chartRange R M i) (chartRange R N i) :=
  existsUnique_appₗ_eq_iff_mapsTo
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    (isAffineOpen_basicOpen_coord R) (iSup_basicOpen_coord_eq_top R) (inf_basicOpen_coord_le R)
    hn f

/-- When both modules restrict injectively, a torus map extends to an
isomorphism exactly when it is bijective on both chart images. -/
theorem existsUnique_iso_appₗ_inf_eq_iff_bijOn_chartRange
    (hm : ∀ i, Function.Injective (M.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (hn : ∀ i, Function.Injective (N.presheaf.map (homOfLE (inf_basicOpen_coord_le R i)).op))
    (f : Γ(M, T) →ₗ[Γ(P, T)] Γ(N, T)) :
    (∃! φ : M ≅ N, φ.hom.appₗ T = f) ↔
      ∀ i, Set.BijOn f (chartRange R M i) (chartRange R N i) :=
  existsUnique_iso_appₗ_eq_iff_bijOn
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    (isAffineOpen_basicOpen_coord R) (iSup_basicOpen_coord_eq_top R) (inf_basicOpen_coord_le R)
    hm hn f

end TauCeti.AlgebraicGeometry.projectiveLine
