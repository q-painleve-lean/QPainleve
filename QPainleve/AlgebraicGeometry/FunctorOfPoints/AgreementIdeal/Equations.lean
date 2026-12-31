/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Fitting
import QPainleve.LinearAlgebra.Dual.FinitePresentation

/-! # Finite equations for the locus of agreement -/

public section

open Module Function LinearMap

universe u v w w₁ w₂ w₃ w₄

namespace CategoryTheory.Functor

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w} {A : CommAlgCat.{v} R}

/-- Two points admit equations for isomorphisms with at most one nonzero
geometric solution up to scaling, every such solution acting invertibly.
The module of equations may have infinite rank. -/
inductive HasIsomorphismEquations (x y : F.obj A) : Prop where
  /-- Give a presentation of equality and verify the two geometric tests. -/
  | mk {M : Type w₁} {N : Type w₂} {V : Type w₃} {W : Type w₄}
      [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
      [Module.Finite A M] [Module.Projective A M] [Module.Projective A N]
      [Module.Finite A V] [Module.Finite A W] [Module.Projective A W] [FaithfulSMul A W]
      (d : M →ₗ[A] N) (b : M →ₗ[A] V →ₗ[A] W)
      (h : d.PresentsAgreement b x y)
      (hd : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
        finrank K (ker (d.baseChange K)) ≤ 1)
      (hb : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
        ∀ t ∈ ker (d.baseChange K), t ≠ 0 → Bijective (b.baseChange₂ K t))

/-- Such equations cut out equality by a finitely generated ideal. -/
theorem HasIsomorphismEquations.exists_isAgreementIdeal_fg
    {x y : F.obj A} (h : F.HasIsomorphismEquations x y) :
    ∃ I : Ideal A, F.IsAgreementIdeal (forget₂ (CommAlgCat R) CommRingCat) x y I ∧ I.FG := by
  cases h with
  | mk d b h hd hb =>
    have := d.finitePresentation_coker_dualMap
    exact ⟨_, h.isAgreementIdeal_fittingIdeal hd hb, TauCeti.fittingIdeal_fg 0⟩

end CategoryTheory.Functor
