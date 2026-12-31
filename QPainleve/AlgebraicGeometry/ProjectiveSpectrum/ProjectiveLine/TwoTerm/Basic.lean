/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Cech.FiniteProjective
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import QPainleve.AlgebraicGeometry.Cohomology.Cech.FiniteFree
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

/-! # Two-term Čech models for the relative projective line -/

public section

open CategoryTheory Limits AlgebraicGeometry ComplexShape
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "π" => (projectiveLine R ↘ Spec (CommRingCat.of R))

/-- The ordered Čech complex of the two standard affine charts, numbered
in coordinate order. The index is lifted to the universe of the scheme. -/
noncomputable abbrev standardOrderedCechComplex (M : (projectiveLine R).Modules) :=
  orderedCechComplex R (coordinateOpens R) M

/-- A finite type, base-flat quasi-coherent module over a Noetherian
coefficient ring has a free two-term model on every affine test scheme
mapping into a suitable neighborhood of a given point. -/
theorem exists_forall_quasiIso_standardOrderedCechComplex [IsNoetherianRing R]
    (M : (projectiveLine R).Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (hM : M.IsFlatOver π) (x : PrimeSpectrum R) :
    ∃ r ∉ x.asIdeal, ∀ (S : Type u) [CommRing S] [Algebra R S],
      IsUnit (algebraMap R S r) → ∀ {N : (projectiveLine S).Modules},
      ((Scheme.Modules.pullback (baseChangeProjection R S)).obj M ≅ N) →
      ∃ (Q : CochainComplex (ModuleCat.{u} S) ℤ) (ψ : Q ⟶ standardOrderedCechComplex S N),
        Q.IsStrictlyGE 0 ∧ Q.IsStrictlyLE 1 ∧
        (∀ i, Module.Finite S (Q.X i) ∧ Module.Free S (Q.X i)) ∧ QuasiIso ψ := by
  obtain ⟨P, h₀, h₁, _, h⟩ :=
    exists_finite_projective_complex_free_near_orderedCechComplex (coordinateOpens R) M
      (by
        simpa only [← coord_eq_ι_basisFun] using
          TauCeti.SymmetricAlgebra.isAffineOpen_finset_inf_basicOpen_ι R (Fin 2 → R)
            (fun i : ULift.{u} (Fin 2) ↦ Pi.basisFun R (Fin 2) i.down))
      (by simpa only [coordinateOpens, iSup_ulift] using iSup_basicOpen_coord_eq_top R)
      ((isFlatOver_over_iff R M).mp hM) (fun _ ↦ inferInstance)
  obtain ⟨r, hr, h⟩ := h x
  refine ⟨r, hr, fun S _ _ hu N e ↦ ?_⟩
  obtain ⟨hQ, hψ⟩ := h S hu
  obtain ⟨ψ, hψ⟩ := hψ (isPullback_baseChangeProjection R S)
    (V := coordinateOpens S) (fun i ↦ baseChangeProjection_preimage_basicOpen_coord R S i.down) e
  have : P.IsStrictlyLE 1 := by simpa using h₁
  exact ⟨_, ψ, HomologicalComplex.map_isStrictlySupported P _ (embeddingUpIntGE 0),
    HomologicalComplex.map_isStrictlySupported P _ (embeddingUpIntLE 1), hQ, hψ⟩

end TauCeti.AlgebraicGeometry.projectiveLine
