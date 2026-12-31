/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Fitting
public import QPainleve.RingTheory.FittingIdeal.Kernel.Uniqueness
import TauCeti.Algebra.Module.Generator.Projective

/-! # The solution line on the agreement locus -/

public section

open CategoryTheory Module LinearMap Function
open scoped TensorProduct

universe u v w

namespace LinearMap.PresentsAgreement

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A : CommAlgCat.{v} R} {x y : F.obj A}
    {M N V W : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    {d : M →ₗ[A] N} {b : M →ₗ[A] V →ₗ[A] W}
    [Module.Finite A M] [Projective A M] [Projective A N]
    [Module.Finite A V] [Module.Finite A W] [Projective A W] [FaithfulSMul A W]
    (h : d.PresentsAgreement b x y)
    (hd : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      ∀ t ∈ ker (d.baseChange K), t ≠ 0 → Bijective (b.baseChange₂ K t))

include h hd hb

/-- After any base change the points agree exactly when a unique line
of solutions acts by a twisted isomorphism. The line can be nontrivial
even though there is an actual isomorphism fppf locally. -/
theorem map_eq_iff_existsUnique_invertible {B : CommAlgCat.{v} R} (f : A ⟶ B) :
    letI : Algebra A B := f.hom.toRingHom.toAlgebra
    F.map f x = F.map f y ↔
      ∃! P : Submodule B (B ⊗[A] M), P ≤ ker (d.baseChange B) ∧ Module.Invertible B P ∧
        Bijective (TensorProduct.lift ((b.baseChange₂ B).comp P.subtype)) := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact ((h.isAgreementIdeal_fittingIdeal hd hb).map_eq_iff f).trans
    (d.existsUnique_invertible_bijective_lift_iff_fittingIdeal_le_ker b B
      (fun K _ _ _ _ _ ↦ hd K) (fun K _ _ _ _ _ ↦ hb K)).symm

end LinearMap.PresentsAgreement
