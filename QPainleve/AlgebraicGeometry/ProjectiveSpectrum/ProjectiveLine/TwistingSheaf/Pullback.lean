/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.TwistingSheaf.Sections
import QPainleve.AlgebraicGeometry.LineBundle.DualComparison

/-! # Pullback of sums of negative twists on the projective line -/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry
open CategoryTheory.Limits (biproduct)
open scoped CategoryTheory.Limits
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {A : Type u} [CommRing A]

local notation "L" => twistingLineBundleOne A
local notation "𝒪" => 𝟙_ (Scheme.Modules (projectiveLine A))

variable (R : Type u) [CommRing R]

/-- Pullback of a sum of relative negative twists after trivializing
its coefficient bundle. -/
theorem nonempty_iso_pullback_tensor_dual_biproduct [Algebra R A]
    {M : (projectiveLine R).Modules} {I : Type} [Finite I]
    (e : (pullback (baseChangeProjection R A)).obj M ≅ ⨁ fun _ : I ↦ 𝒪) :
    Nonempty ((pullback (baseChangeProjection R A)).obj
      (M ⊗ (twistingLineBundleOne R).dual.obj) ≅ ⨁ fun _ : I ↦ (L).dual.obj) := by
  let i := baseChangeProjection R A
  let D := twistingLineBundleOne R
  let d := i.pullbackDualIsoOfIso D L (pullbackTwistingLineBundleOneIso R A)
  refine ⟨asIso (Functor.OplaxMonoidal.δ (pullback i) _ _) ≪≫ tensorIso e d ≪≫ ?_⟩
  exact (tensorRight (L).dual.obj).mapBiproduct (fun _ : I ↦ 𝒪) ≪≫
    biproduct.mapIso fun _ ↦ λ_ (L).dual.obj

end TauCeti.AlgebraicGeometry.projectiveLine
