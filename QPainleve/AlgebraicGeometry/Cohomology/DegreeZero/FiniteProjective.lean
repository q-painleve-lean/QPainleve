/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import TauCeti.AlgebraicGeometry.VectorBundle.Pushforward
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Pushforward

/-! # Finite projective sections under extensions and finite flat pushforward -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

local notation "π" => (X ↘ Spec (CommRingCat.of R))

/-- If the ends of a short exact sequence have finite projective sections
and the kernel has no first cohomology, the middle term also has finite
projective sections. -/
theorem _root_.CategoryTheory.ShortComplex.ShortExact.finite_projective_cohomology_zero
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    [Module.Finite R (Cohomology S.X₁ 0)] [Module.Projective R (Cohomology S.X₁ 0)]
    [Module.Finite R (Cohomology S.X₃ 0)] [Module.Projective R (Cohomology S.X₃ 0)]
    (h : Subsingleton (Cohomology S.X₁ 1)) :
    Module.Finite R (Cohomology S.X₂ 0) ∧ Module.Projective R (Cohomology S.X₂ 0) := by
  have := hS.mono_f
  have hi : Function.Injective (cohomologyMapBaseLinear R X S.f 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_injective S.f
  have hs : Function.Surjective (cohomologyMapBaseLinear R X S.g 0) := by
    rw [coe_cohomologyMapBaseLinear]
    exact cohomologyMap_surjective hS 0 1 rfl h
  have hex := exact_cohomologyMapBaseLinear_cohomologyMapBaseLinear R X hS 0
  exact ⟨Module.Finite.of_exact hex hs, Module.Projective.of_exact hi hs hex⟩

/-- A bundle on a scheme finite, flat and locally of finite presentation
over the base gives a sheaf with finite projective sections and no higher
cohomology after direct image along an affine morphism. -/
theorem finite_projective_cohomology_zero_pushforward_of_finite_flat
    {Z : Scheme.{u}} (j : Z ⟶ X) [IsAffineHom j]
    [IsFinite (j ≫ π)] [Flat (j ≫ π)] [LocallyOfFinitePresentation (j ≫ π)]
    (L : FiniteLocallyFreeSheaf Z) :
    let Q := (pushforward j).obj L.obj
    Module.Finite R (Cohomology Q 0) ∧ Module.Projective R (Cohomology Q 0) ∧
      ∀ n : ℕ, Subsingleton (Cohomology Q (n + 1)) := by
  let Q := (pushforward j).obj L.obj
  have h := isFiniteLocallyFree_pushforward (j ≫ π) L.property
  have hQ : isFiniteLocallyFree (Spec (.of R)) ((pushforward π).obj Q) :=
    (isFiniteLocallyFree _).prop_of_iso ((pushforwardComp j π).app L.obj).symm h
  obtain ⟨hf, hp⟩ := finite_projective_globalSections_of_isFiniteLocallyFree_pushforward Q hQ
  let e := (cohomologyZeroBaseLinearEquiv R X Q).symm
  refine ⟨.equiv e, .of_equiv e, fun n ↦ ?_⟩
  have := subsingleton_cohomology_succ_of_isAffineHom (j ≫ π) L.obj n
  let t := (j.cohomologyPushforwardIsoOfIsAffineHom L.obj (n + 1)).addCommGroupIsoToAddEquiv
  exact t.injective.subsingleton

end AlgebraicGeometry.Scheme.Modules
