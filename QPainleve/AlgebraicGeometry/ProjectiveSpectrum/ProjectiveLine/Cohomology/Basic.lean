/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.CohomologyAndBaseChange
public import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Flat
import QPainleve.AlgebraicGeometry.Cohomology.MayerVietoris.Basic

/-! # First cohomology and base change on the relative projective line -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "π" => (P ↘ Spec (CommRingCat.of R))
local notation "D(" i ")" => Proj.basicOpen 𝒜 (coord R i)

/-- Every first cohomology class of a quasi-coherent module on the projective
line is the boundary of a section over the common torus. -/
theorem mayerVietorisBoundaryLinear_surjective (N : (P).Modules) [N.IsQuasicoherent] :
    Function.Surjective (mayerVietorisBoundaryLinear N D(0) D(1) (basicOpen_coord_sup_eq_top R)) :=
  TauCeti.AlgebraicGeometry.mayerVietorisBoundaryLinear_surjective N _ _
    (basicOpen_coord_sup_eq_top R)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 0) 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 1) 0)

/-- A morphism surjective on sections over the common torus induces a
surjection on first cohomology. The target need only be quasi-coherent. -/
theorem cohomologyMapLinear_one_surjective_of_surjective_app_inf
    {M N : (P).Modules} [N.IsQuasicoherent] (f : M ⟶ N)
    (hf : Function.Surjective (f.app (D(0) ⊓ D(1)))) :
    Function.Surjective (cohomologyMapLinear f 1) :=
  AlgebraicGeometry.Scheme.Modules.cohomologyMapLinear_one_surjective_of_surjective_app_inf
    f (basicOpen_coord_sup_eq_top R)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 0) 0)
    (subsingleton_cohomologyOn_succ_of_isAffineOpen N (isAffineOpen_basicOpen_coord R 1) 0) hf

/-- For a quasi-coherent module on the projective line, vanishing of
first cohomology persists under every extension of the base ring. -/
theorem subsingleton_cohomology_one_pullback_baseChangeProjection
    (M : (P).Modules) [M.IsQuasicoherent] (h : Subsingleton (Cohomology M 1))
    (S : Type u) [CommRing S] [Algebra R S] :
    Subsingleton (Cohomology ((Scheme.Modules.pullback (baseChangeProjection R S)).obj M) 1) :=
  subsingleton_cohomology_one_pullback (isPullback_baseChangeProjection R S) M
    (isAffineOpen_basicOpen_coord R 0) (isAffineOpen_basicOpen_coord R 1)
    ((isAffineOpen_basicOpen_coord R 0).inf (isAffineOpen_basicOpen_coord R 1))
    (basicOpen_coord_sup_eq_top R)

/-- If first cohomology vanishes and the sheaf is flat over the base,
global sections are flat and the canonical map on them is bijective
after arbitrary base change. -/
theorem flat_and_bijective_cohomologyBaseChange_zero
    (M : (P).Modules) [M.IsQuasicoherent] (hM : M.IsFlatOver π)
    (h : Subsingleton (Cohomology M 1)) :
    Module.Flat R (Cohomology M 0) ∧ ∀ (S : Type u) [CommRing S] [Algebra R S],
      Function.Bijective (cohomologyBaseChange (isPullback_baseChangeProjection R S).toCommSq
        M 0) := by
  have hU := isAffineOpen_basicOpen_coord R 0
  have hV := isAffineOpen_basicOpen_coord R 1
  have hW := hU.inf hV
  have := hM.flat_sectionsBase_of_isAffineOpen hW
  exact ⟨hM.flat_cohomology_zero_of_two_affine_opens hU hV hW (basicOpen_coord_sup_eq_top R),
    fun S _ _ ↦ bijective_cohomologyBaseChange_zero_of_subsingleton_cohomology_one
      (isPullback_baseChangeProjection R S) M hU hV hW (basicOpen_coord_sup_eq_top R)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
