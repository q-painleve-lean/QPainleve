/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Generation
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Proper
public import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization

/-! # Generation of perfect complexes on polynomial projective space -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open DerivedCategory CategoryTheory.ObjectProperty

universe u v

namespace AlgebraicGeometry.Proj

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type (max u v)) (I : Type v) [CommRing R] [IsNoetherianRing R] [Finite I]
    [HasDerivedCategory.{max u v} (Proj (MvPolynomial.homogeneousSubmodule I R)).Modules]

local notation "𝒜" => MvPolynomial.homogeneousSubmodule I R
local notation "Y" => Proj 𝒜

/-- All twists, placed in degree zero, generate the perfect complexes on
polynomial projective space over an arbitrary Noetherian ring. -/
theorem triangEnvelope_polynomialTwistingSheaf_eq_isPerfect :
    (ofObj (fun m : ℤ ↦
      (singleFunctor (Scheme.Modules Y) 0).obj (twistingSheaf 𝒜 m))).triangEnvelope =
      Scheme.Modules.isPerfect Y := by
  have : IsLocallyNoetherian Y :=
    LocallyOfFiniteType.isLocallyNoetherian (Proj.toSpecCoeff _)
  have : CompactSpace Y :=
    QuasiCompact.compactSpace_of_compactSpace (Proj.toSpecCoeff _)
  -- Index the coordinates by their range to match the universe of the graded ring.
  let x : I → MvPolynomial I R := MvPolynomial.X
  have hx (a : Set.range x) : a.val ∈ 𝒜 1 := by
    obtain ⟨_, i, rfl⟩ := a
    exact MvPolynomial.X_mem_homogeneousSubmodule i
  have hcover : ⨆ a : Set.range x, Proj.basicOpen 𝒜 a.val = ⊤ :=
    (iSup_range' (Proj.basicOpen 𝒜) x).trans
      (Proj.iSup_basicOpen_eq_top 𝒜 x (MvPolynomial.irrelevant_eq_span_X I R).le)
  have : IsNoetherian Y := {}
  exact triangEnvelope_twistingSheaf_eq_isPerfect _ hx hcover

end AlgebraicGeometry.Proj
