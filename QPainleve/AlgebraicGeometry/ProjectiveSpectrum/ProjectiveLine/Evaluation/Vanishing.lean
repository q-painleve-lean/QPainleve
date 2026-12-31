/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.HigherDirectImage.TwoOpens
public import QPainleve.AlgebraicGeometry.Cohomology.ProjectiveLine.FinitePresentation
import QPainleve.AlgebraicGeometry.Cohomology.Fiber.Detection
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree

/-! # Vanishing and direct images on the projective line over any ring -/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "π(" A ")" => (projectiveLine A ↘ Spec (CommRingCat.of A))
local notation "PB(" A ")" => pullback (baseChangeProjection R A)

/-- First cohomology of a finite type quasi-coherent sheaf vanishes
if it vanishes after base changes covering the closed points. -/
theorem subsingleton_cohomology_one_of_forall_baseChangeProjection
    (M : (projectiveLine R).Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    {J : Type*} (A : J → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (ha : ∀ x : PrimeSpectrum R, x.asIdeal.IsMaximal →
      ∃ j, ∃ y : PrimeSpectrum (A j), y.comap (algebraMap R (A j)) = x)
    (ht : ∀ j, Subsingleton (Cohomology ((PB(A j)).obj M) 1)) :
    Subsingleton (Cohomology M 1) := by
  have := finite_cohomology_one R M
  refine subsingleton_cohomology_of_card_le_of_forall_pullback
    (fun i ↦ Proj.basicOpen
      (TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)) (coord R i))
    (fun s hs ↦ IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_basicOpen_coord R i)
    (iSup_basicOpen_coord_eq_top R) M (by simp) A ha
    (fun j ↦ baseChangeProjection R (A j)) (fun j ↦ isPullback_baseChangeProjection R (A j)) ht

/-- If a vector bundle has vanishing first cohomology, its direct image
is a vector bundle and the canonical comparison is invertible on every
affine change of base. -/
theorem isFiniteLocallyFree_pushforward_and_isIso_baseChange_of_subsingleton_cohomology_one
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) [Subsingleton (Cohomology E.obj 1)] :
    isFiniteLocallyFree (Spec (.of R)) ((pushforward π(R)).obj E.obj) ∧
    ∀ (S : Type u) [CommRing S] [Algebra R S],
      IsIso ((pushforwardBaseChange (isPullback_baseChangeProjection R S).toCommSq).app E.obj) := by
  have := finitePresentation_cohomology_zero_of_subsingleton_cohomology_one R E
  have hu := isAffineOpen_basicOpen_coord R 0
  have hv := isAffineOpen_basicOpen_coord R 1
  have hi := hu.inf hv
  have hf := isFlatOver_of_isFiniteLocallyFree π(R) E.property
  refine ⟨isFiniteLocallyFree_pushforward_of_subsingleton_cohomology_one E.obj hu hv hi
    (basicOpen_coord_sup_eq_top R) hf, fun S _ _ ↦ ?_⟩
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj E.obj).obj (Opposite.op _)) :=
    flat_sections_of_flat_stalk R E.obj hi fun x ↦ (isFlatOver_over_iff R E.obj).mp hf x
  exact isIso_pushforwardBaseChange_of_subsingleton_cohomology_one E.obj hu hv hi
    (basicOpen_coord_sup_eq_top R) (isPullback_baseChangeProjection R S)

end TauCeti.AlgebraicGeometry.projectiveLine
