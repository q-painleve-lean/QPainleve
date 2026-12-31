/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.DifferenceConnection.Horizontal.Evaluation
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Equations
public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Flag.Equations

/-!
# Isomorphism equations from horizontal maps

For a pair of objects with equations for regular maps, the degree test on
the geometric connections supplies both the dimension bound and the
invertibility test. Finite flag conditions can be imposed afterwards.

These criteria produce the local hypothesis of
`TauCeti.FunctorOfPoints.exists_isSeparated_and_fg_agreementIdeal_of_isomorphismEquations`.
The actual comparison of solutions with horizontal maps and the
interpretation of agreement over test rings are inputs.
-/

public section

open CategoryTheory Module LinearMap Function

universe u v w z


namespace CategoryTheory.Functor

universe v₁ v₂ v₃ v₄

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type z} {A : CommAlgCat.{v} R}
    {M : Type v₁} {N : Type v₂} {V : Type v₃} {W : Type v₄}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    [Module.Finite A M] [Module.Projective A M] [Module.Projective A N]
    [Module.Finite A V] [Module.Finite A W] [Module.Projective A W] [FaithfulSMul A W]
    {d : M →ₗ[A] N} {b : M →ₗ[A] V →ₗ[A] W}
    {x y : F.obj A}

/-- A presentation of agreement by equations whose geometric solutions
are regular horizontal maps satisfies both geometric tests. -/
theorem HasIsomorphismEquations.of_horizontal
    (h : d.PresentsAgreement b x y)
    (he : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      (d.baseChange K).HasHorizontalEvaluation.{v, w} (b.baseChange₂ K)) :
    F.HasIsomorphismEquations.{u, v, z, v₁, v₂, v₃, v₄} x y :=
  .mk d b h (fun K _ _ _ ↦ (he K).finrank_ker_le_one)
    (fun K _ _ _ t ht hn ↦ (he K).bijective_of_ne_zero (t := t) ht hn)

/-- Finitely many inclusions of finitely generated source stages give
isomorphism equations with finite free target. The horizontal comparison
is needed only before imposing the inclusions. -/
theorem HasIsomorphismEquations.of_horizontal_with_flags
    {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, AddCommMonoid (X i)] [∀ i, Module A (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module A (Y i)]
    {c : ∀ i, M →ₗ[A] X i →ₗ[A] Y i}
    {P : ∀ i, Submodule A (X i)} {Q : ∀ i, Submodule A (Y i)}
    [∀ i, Module.Projective A (Y i ⧸ Q i)]
    (h : d.PresentsFlaggedAgreement b c P Q x y) (hp : ∀ i, (P i).FG)
    (he : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      (d.baseChange K).HasHorizontalEvaluation.{v, w} (b.baseChange₂ K)) :
    F.HasIsomorphismEquations.{u, v, z, v₁, v, v₃, v₄} x y := by
  obtain ⟨n, e, hf, hk⟩ := h.exists_presentsAgreement hp
  exact .of_horizontal hf fun K _ _ _ ↦ (he K).mono (hk K)

end CategoryTheory.Functor
