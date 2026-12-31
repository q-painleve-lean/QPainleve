/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Jacobson.Artinian
import TauCeti.RingTheory.Artinian.FiniteLength

/-! # Restriction of scalars for a module of finite length -/

public section

/-- A module of finite length over a finite type algebra over a Jacobson
ring is finite over the base. In particular, colengths on affine varieties
can be measured by vector space dimension over the ground field. -/
theorem IsFiniteLength.finite_of_finiteType (R : Type*) {A M : Type*}
    [CommRing R] [IsJacobsonRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (h : IsFiniteLength A M) : Module.Finite R M := by
  let I := Module.annihilator A M
  have : IsArtinianRing (A ⧸ I) := TauCeti.isArtinianRing_quotient_annihilator h
  have := Module.finite_of_isArtinianRing R (A ⧸ I)
  let := (Module.isTorsionBySet_annihilator A M).module
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp h).1
  have : Module.Finite (A ⧸ I) M := Module.Finite.of_restrictScalars_finite A _ M
  have : IsScalarTower R (A ⧸ I) M := IsScalarTower.of_algebraMap_smul fun r x ↦
    IsScalarTower.algebraMap_smul A r x
  exact Module.Finite.trans (A ⧸ I) M
