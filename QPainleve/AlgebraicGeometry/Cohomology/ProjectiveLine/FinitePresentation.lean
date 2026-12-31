/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import QPainleve.AlgebraicGeometry.Cohomology.FinitePresentation
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.DimensionShifting
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.TwistingSheaf.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FinitePresentation
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalGeneration
import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact

/-!
# Finitely presented cohomology on the projective line

A quotient of a sum of negative twists has a presentation in degree one.
If its first cohomology vanishes, sections are the kernel of a split
surjection in degree one. Neither argument requires a Noetherian ring.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "P" => projectiveLine R
local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" n ")" => Proj.twistingSheaf 𝒜 n

/-- Resolve a finite type quasi-coherent sheaf by a bundle with no
sections and with projective first cohomology. -/
theorem exists_epi_subsingleton_cohomology_zero_and_projective_cohomology_one
    (M : (P).Modules) [M.IsQuasicoherent] [M.IsFiniteType] :
    ∃ (L : FiniteLocallyFreeSheaf P) (p : L.obj ⟶ M), Epi p ∧
      Subsingleton (Cohomology L.obj 0) ∧ Module.Projective R (Cohomology L.obj 1) := by
  obtain ⟨n, hn, I, _, p, _⟩ := ((Filter.eventually_gt_atTop 0).and
    (Proj.eventually_exists_epi_free_tensor_twistingSheaf (coord R) (coord_mem R)
      (iSup_basicOpen_coord_eq_top R) M)).exists
  let L : FiniteLocallyFreeSheaf P := ⟨_, isFiniteLocallyFree_tensor_twistingSheaf R
    (isFiniteLocallyFree_free P I) (-(n : ℤ))⟩
  let A := 𝒪(-(n : ℤ))
  have : Fintype I := .ofFinite I
  have : HasBiproduct (C := (P).Modules) fun _ : I ↦ A := HasBiproduct.of_hasCoproduct _
  let e : L.obj ≅ ⨁ fun _ : I ↦ A :=
    β_ _ _ ≪≫ (A.biproductConstIsoTensorFree (R := (P).sheaf) I).symm
  let b (q : ℕ) := cohomologyBaseLinearEquivOfIso R e q ≪≫ₗ
    cohomologyBiproductLinearEquiv R (fun _ : I ↦ A) q
  refine ⟨L, p, inferInstance, ?_, Module.Projective.of_equiv (b 1).symm⟩
  have : Subsingleton (Cohomology A 0) :=
    TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg
      (by omega) (Pi.basisFun R (Fin 2))
  exact (b 0).injective.subsingleton

/-- First cohomology on the relative projective line is finitely
presented for any finitely presented sheaf. -/
theorem finitePresentation_cohomology_one
    (M : (P).Modules) [M.IsFinitePresentation] :
    Module.FinitePresentation R (Cohomology M 1) := by
  obtain ⟨L, p, _, _, hL⟩ :=
    exists_epi_subsingleton_cohomology_zero_and_projective_cohomology_one R M
  have := isFiniteType_kernel_of_epi p
  have := finite_cohomology_one R L.obj
  exact finitePresentation_cohomology_X₃_of_subsingleton_X₁ R
    (TauCeti.kernelSequence_shortExact p) 1 (finite_cohomology_one R (kernel p))
    (Module.finitePresentation_of_projective R (Cohomology L.obj 1))
    ((Pi.basisFun R (Fin 2)).subsingleton_cohomology_proj_of_card_le (kernel p) 2 (by simp))

/-- If a bundle has vanishing first cohomology, its module of sections
is finitely presented over the coefficient ring. -/
theorem finitePresentation_cohomology_zero_of_subsingleton_cohomology_one
    (E : FiniteLocallyFreeSheaf P) [Subsingleton (Cohomology E.obj 1)] :
    Module.FinitePresentation R (Cohomology E.obj 0) := by
  obtain ⟨L, p, _, h₀, h₁⟩ :=
    exists_epi_subsingleton_cohomology_zero_and_projective_cohomology_one R E.obj
  have hs := TauCeti.kernelSequence_shortExact p
  have hk : isFiniteLocallyFree P (kernel p) := hs.isFiniteLocallyFree_X₁ L.property E.property
  have := hk.2
  exact finitePresentation_cohomology_X₃_of_projective_X₂ R hs 0
    (finitePresentation_cohomology_one R (kernel p)) h₁ h₀
    (inferInstanceAs (Subsingleton (Cohomology E.obj 1)))

end TauCeti.AlgebraicGeometry.projectiveLine
