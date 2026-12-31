/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.HigherDirectImage.TwoOpens
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Cohomology.FinitePresentation
import QPainleve.AlgebraicGeometry.Cohomology.Fiber.Detection
import QPainleve.AlgebraicGeometry.Cohomology.Free
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pullback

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

/-- A bundle pulled back from the affine base has vanishing first cohomology. -/
theorem subsingleton_cohomology_one_pullback
    (V : FiniteLocallyFreeSheaf (Spec (.of R))) :
    Subsingleton (Cohomology ((pullback π(R)).obj V.obj) 1) := by
  let E := (FiniteLocallyFreeSheaf.pullback π(R)).obj V
  have h : (FiniteLocallyFreeSheaf.pullback π(R)).essImage E := ⟨V, ⟨Iso.refl _⟩⟩
  refine (subsingleton_cohomology_congr
    ((FiniteLocallyFreeSheaf.pullbackCompιIso π(R)).app V) 1).mp ?_
  refine subsingleton_cohomology_one_of_forall_baseChangeProjection R E.obj
    (fun x : PrimeSpectrum R ↦ x.asIdeal.ResidueField) (fun x _ ↦ ?_) fun x ↦ ?_
  · exact ⟨x, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext x.asIdeal.ker_algebraMap_residueField⟩
  · obtain ⟨n, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_iso_free_of_mem_essImage_pullback h
      (isPullback_baseChangeProjection R x.asIdeal.ResidueField).toCommSq
    refine (subsingleton_cohomology_congr
      (((FiniteLocallyFreeSheaf.pullbackCompιIso _).app E).symm ≪≫
        (isFiniteLocallyFree _).ι.mapIso e) 1).mpr ?_
    have := subsingleton_cohomology_one_trivial x.asIdeal.ResidueField
    exact subsingleton_cohomology_free_of_unit (ULift.{u} (Fin n)) 1
      (trivialCohomologyBaseLinearEquiv x.asIdeal.ResidueField _ 1).symm.injective.subsingleton

/-- If a vector bundle has vanishing first cohomology, its direct image
is a vector bundle and the canonical comparison is invertible on every
affine change of base. -/
theorem
    isFiniteLocallyFree_pushforward_and_isIso_pushforwardBaseChange_of_subsingleton_cohomology_one
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) [Subsingleton (Cohomology E.obj 1)] :
    isFiniteLocallyFree (Spec (.of R)) ((pushforward π(R)).obj E.obj) ∧
    ∀ {S : Type u} [CommRing S] [Algebra R S] {Y : Scheme.{u}} [Y.Over (Spec (.of S))]
      {g : Y ⟶ projectiveLine R} (H : IsPullback g (Y ↘ Spec (.of S)) π(R)
        (Spec.map (CommRingCat.ofHom (algebraMap R S)))),
      IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  have := finitePresentation_cohomology_zero_of_subsingleton_cohomology_one R E
  have hu := isAffineOpen_basicOpen_coord R 0
  have hv := isAffineOpen_basicOpen_coord R 1
  have hi := hu.inf hv
  have hf := isFlatOver_of_isFiniteLocallyFree π(R) E.property
  refine ⟨isFiniteLocallyFree_pushforward_of_subsingleton_cohomology_one E.obj hu hv hi
    (basicOpen_coord_sup_eq_top R) hf, fun H ↦ ?_⟩
  have : Module.Flat R (((sectionsBasePresheafFunctor R).obj E.obj).obj (Opposite.op _)) :=
    flat_sections_of_flat_stalk R E.obj hi fun x ↦ (isFlatOver_over_iff R E.obj).mp hf x
  exact isIso_pushforwardBaseChange_of_subsingleton_cohomology_one E.obj hu hv hi
    (basicOpen_coord_sup_eq_top R) H

end TauCeti.AlgebraicGeometry.projectiveLine
