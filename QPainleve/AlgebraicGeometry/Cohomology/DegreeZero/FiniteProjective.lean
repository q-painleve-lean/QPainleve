/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pushforward

/-! # Finite projective sections under finite flat pushforward -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "π" => (X ↘ Spec (CommRingCat.of R))

/-- A bundle on a scheme finite, flat and locally of finite presentation
over the base has finite projective sections after direct image. -/
theorem finite_projective_cohomology_zero_pushforward_of_finite_flat
    {Z : Scheme.{u}} (j : Z ⟶ X)
    [IsFinite (j ≫ π)] [Flat (j ≫ π)] [LocallyOfFinitePresentation (j ≫ π)]
    (L : FiniteLocallyFreeSheaf Z) :
    let Q := (pushforward j).obj L.obj
    Module.Finite R (Cohomology Q 0) ∧ Module.Projective R (Cohomology Q 0) := by
  let Q := (pushforward j).obj L.obj
  have h := isFiniteLocallyFree_pushforward (j ≫ π) L.property
  have hQ : isFiniteLocallyFree (Spec (.of R)) ((pushforward π).obj Q) :=
    (isFiniteLocallyFree _).prop_of_iso ((pushforwardComp j π).app L.obj).symm h
  obtain ⟨hf, hp⟩ := finite_projective_globalSections_of_isFiniteLocallyFree_pushforward Q hQ
  let e := (cohomologyZeroBaseLinearEquiv R X Q).symm
  exact ⟨.equiv e, .of_equiv e⟩

end AlgebraicGeometry.Scheme.Modules
