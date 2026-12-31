/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.ProjectiveLine.Vanishing
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Evaluation.Basic
import QPainleve.Topology.ClosedPoints
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pullback

/-!
# Evaluation on the projective line with trivial geometric fibres

Closed points suffice, and the rank of the trivializations can vary.
The coefficient ring may be nonreduced and need not be Noetherian.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "π(" A ")" => (projectiveLine A ↘ Spec (CommRingCat.of A))
local notation "PB(" A ")" => pullback (baseChangeProjection R A)

/-- If a bundle comes from the base after each of a family of affine
base changes covering the closed points, evaluation recovers it from its finite
locally free direct image. The comparison on direct images is invertible
after every further base change, including nonflat ones. -/
theorem
    isFiniteLocallyFree_pushforward_and_isIso_counit_and_pushforwardBaseChange_of_pullbacks
    (E : FiniteLocallyFreeSheaf (projectiveLine R))
    {J : Type*} (A : J → Type u) [∀ j, CommRing (A j)] [∀ j, Algebra R (A j)]
    (ha : ∀ x : PrimeSpectrum R, x.asIdeal.IsMaximal →
      ∃ j, ∃ y : PrimeSpectrum (A j), y.comap (algebraMap R (A j)) = x)
    (ht : ∀ j, ∃ V : FiniteLocallyFreeSheaf (Spec (.of (A j))),
      Nonempty ((pullback π(A j)).obj V.obj ≅ (PB(A j)).obj E.obj)) :
    isFiniteLocallyFree (Spec (.of R)) ((pushforward π(R)).obj E.obj) ∧
    IsIso ((pullbackPushforwardAdjunction π(R)).counit.app E.obj) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ Spec (.of R)} {k : Z ⟶ projectiveLine R} {p : Z ⟶ T}
      (H : IsPullback k p π(R) g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  have : Subsingleton (Cohomology E.obj 1) := by
    refine subsingleton_cohomology_one_of_forall_baseChangeProjection R E.obj A ha fun j ↦ ?_
    obtain ⟨V, ⟨e⟩⟩ := ht j
    exact (subsingleton_cohomology_congr e 1).mp (subsingleton_cohomology_one_pullback (A j) V)
  obtain ⟨hp, hb⟩ :=
    isFiniteLocallyFree_pushforward_and_isIso_pushforwardBaseChange_of_subsingleton_cohomology_one
      R E
  have he : IsIso ((pullbackPushforwardAdjunction π(R)).counit.app E.obj) := by
    refine (isIso_counit_iff_of_isIso_pushforwardBaseChange_of_specializes π(R)
      E (isFiniteLocallyFree_pullback _ hp)
      (fun j ↦ (isPullback_baseChangeProjection R (A j)).toCommSq)
      (fun x ↦ by
        obtain ⟨z, -, hsz, hz⟩ :=
          isCompact_univ.exists_specializes_isClosed isClosed_univ (Set.mem_univ (π(R) x))
        obtain ⟨j, t, rfl⟩ := ha z ((PrimeSpectrum.isClosed_singleton_iff_isMaximal z).mp hz)
        obtain ⟨w, hw, he⟩ := (π(R)).isClosedMap.specializingMap hsz
        obtain ⟨y, hy, _⟩ := Scheme.exists_preimage_of_isPullback
          (isPullback_baseChangeProjection R (A j)) w t he
        exact ⟨j, y, hy.symm ▸ hw⟩)
      (fun j ↦ hb (isPullback_baseChangeProjection R (A j)))).mpr fun j ↦ ?_
    obtain ⟨V, ⟨e⟩⟩ := ht j
    exact isIso_counit_of_iso_pullback_of_isIso_app π(A j)
      (isIso_app_of_isPullback (isPullback_baseChangeProjection R (A j))) V e
  exact ⟨hp, he, fun H ↦ isIso_pushforwardBaseChange_app_of_isIso_counit π(R) H.toCommSq
    E.obj (isFiniteLocallyFree_pullback _ hp) he (isIso_app_of_isPullback H)⟩

local notation "K" I:arg => AlgebraicClosure (Ideal.ResidueField I)

/-- Triviality on one geometric fibre over each closed point suffices
for evaluation to be invertible and for the direct image to be finite
locally free and commute with arbitrary base change. -/
theorem
    isFiniteLocallyFree_pushforward_and_isIso_counit_and_pushforwardBaseChange_of_trivial_fibers
    (E : FiniteLocallyFreeSheaf (projectiveLine R))
    (ht : ∀ (I : Ideal R) [I.IsMaximal], ∃ n : ℕ,
      Nonempty ((PB(K I)).obj E.obj ≅ SheafOfModules.free (ULift.{u} (Fin n)))) :
    isFiniteLocallyFree (Spec (.of R)) ((pushforward π(R)).obj E.obj) ∧
    IsIso ((pullbackPushforwardAdjunction π(R)).counit.app E.obj) ∧
    ∀ {T Z : Scheme.{u}} {g : T ⟶ Spec (.of R)} {k : Z ⟶ projectiveLine R} {p : Z ⟶ T}
      (H : IsPullback k p π(R) g), IsIso ((pushforwardBaseChange H.toCommSq).app E.obj) := by
  let J := {I : Ideal R // I.IsMaximal}
  let (j : J) : j.val.IsMaximal := j.property
  refine isFiniteLocallyFree_pushforward_and_isIso_counit_and_pushforwardBaseChange_of_pullbacks
    R E (fun j : J ↦ K j.val) (fun x hx ↦ ?_) (fun j ↦ ?_)
  · refine ⟨⟨x.asIdeal, hx⟩, ⟨⊥, Ideal.isPrime_bot⟩, PrimeSpectrum.ext ?_⟩
    change RingHom.ker (algebraMap R (K x.asIdeal)) = x.asIdeal
    rw [IsScalarTower.algebraMap_eq R x.asIdeal.ResidueField (K x.asIdeal),
      RingHom.ker_comp_of_injective _ (algebraMap x.asIdeal.ResidueField (K x.asIdeal)).injective,
      Ideal.ker_algebraMap_residueField]
  · obtain ⟨n, ⟨e⟩⟩ := ht j.val
    exact ⟨FiniteLocallyFreeSheaf.free _ (ULift.{u} (Fin n)),
      ⟨SheafOfModules.pullbackObjFreeIso (π(K j.val)).toRingCatSheafHom _ ≪≫ e.symm⟩⟩

/-- The essential image of pullback from the base is detected by
triviality over the algebraic closures of the closed residue fields. -/
theorem mem_essImage_pullback_iff_trivial_geometric_fibers
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    (FiniteLocallyFreeSheaf.pullback π(R)).essImage E ↔
      ∀ (I : Ideal R) [I.IsMaximal], ∃ n : ℕ,
        Nonempty ((PB(K I)).obj E.obj ≅ SheafOfModules.free (ULift.{u} (Fin n))) := by
  constructor
  · intro h I _
    obtain ⟨n, ⟨e⟩⟩ := FiniteLocallyFreeSheaf.exists_iso_free_of_mem_essImage_pullback h
      (isPullback_baseChangeProjection R (K I)).toCommSq
    exact ⟨n, ⟨((FiniteLocallyFreeSheaf.pullbackCompιIso _).app E).symm ≪≫
      (isFiniteLocallyFree _).ι.mapIso e⟩⟩
  · intro ht
    obtain ⟨hp, he, _⟩ :=
      isFiniteLocallyFree_pushforward_and_isIso_counit_and_pushforwardBaseChange_of_trivial_fibers
        R E ht
    exact FiniteLocallyFreeSheaf.mem_essImage_pullback_iff_exists.mpr
      ⟨_, hp, ⟨asIso ((pullbackPushforwardAdjunction π(R)).counit.app E.obj)⟩⟩

end TauCeti.AlgebraicGeometry.projectiveLine
