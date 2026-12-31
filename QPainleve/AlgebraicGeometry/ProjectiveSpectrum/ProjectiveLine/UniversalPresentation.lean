/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.TestScheme
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LocalPresentation
import QPainleve.Topology.Sets.Opens
import QPainleve.AlgebraicGeometry.Modules.Flat.LocallyFree
import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Basic

/-!
# Uniform local presentations of bundles on the relative projective line

The bound on the twist can be chosen over the original base. For each
twist past the bound one can choose a finite affine cover and **one
matrix on each member**, before quantifying over test schemes. Thus no
flatness assumption on a test ring or Noetherian hypothesis on the base
is needed.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (R : Type u) [CommRing R]

local notation "𝒜" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
local notation "𝒪(" d ")" => Proj.twistingSheaf 𝒜 d
local notation "S" => Spec (CommRingCat.of R)

/-- For each sufficiently large twist there is a finite affine cover
with a linear matrix on each chart. Evaluating its coefficients along
any affine test morphism gives an exact presentation on that test scheme. -/
theorem eventually_exists_finite_cover_forall_hasLinearPresentation
    (E : FiniteLocallyFreeSheaf (projectiveLine R)) :
    ∀ᶠ n : ℕ in Filter.atTop,
      ∃ 𝒰 : Finset (S).Opens, (∀ s : S, ∃ U ∈ 𝒰, s ∈ U) ∧
        ∀ U ∈ 𝒰, ∃ (hU : IsAffineOpen U) (m l : ℕ)
          (B : Matrix (Fin m) (Fin l) (Fin 2 → Γ(S, U))),
          ∀ {C : CommRingCat.{u}} (q : Spec C ⟶ Spec Γ(S, U)),
            let : Algebra R C := (Spec.preimage (q ≫ hU.fromSpec)).hom.toAlgebra
            HasLinearPresentation C
              ((pullback (baseChangeProjection R C)).obj (E.obj ⊗ 𝒪(n)))
              (B.map fun v i ↦ (Spec.preimage q).hom (v i)) := by
  filter_upwards [eventually_exists_mem_forall_shortExact_linearMatrix R E] with n hn
  obtain ⟨𝒰, hu, h⟩ := CompactSpace.exists_finset_opens_cover hn
  refine ⟨𝒰, hu, ?_⟩
  intro U hU
  obtain ⟨a, m, l, hb⟩ := h U hU
  obtain ⟨B, f, hf, he⟩ := hb a.fromSpec (by rw [a.range_fromSpec])
  refine ⟨a, m, l, B, fun {C} q ↦ ?_⟩
  have hM := isFiniteLocallyFree_tensor_twistingSheaf R E.property n
  refine HasLinearPresentation.of_spec_comp (R := .of R) (p := a.fromSpec) ?_ ?_ q
  · exact (hasLinearPresentation_iff _ B).mpr ⟨f, hf, he⟩
  · let : Algebra R Γ(S, U) := (Spec.preimage a.fromSpec).hom.toAlgebra
    exact isFlatOver_of_isFiniteLocallyFree _ (isFiniteLocallyFree_pullback _ hM)

end TauCeti.AlgebraicGeometry.projectiveLine
