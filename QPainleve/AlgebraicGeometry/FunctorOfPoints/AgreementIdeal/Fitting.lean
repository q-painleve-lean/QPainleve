/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Basic
public import QPainleve.RingTheory.FittingIdeal.Kernel.Local
import TauCeti.Algebra.Module.Generator.Projective

/-! # The agreement ideal from local isomorphisms

The two points agree when an isomorphism exists fppf locally. A linear
system parametrizes candidate maps, which can be tested for invertibility
by evaluation. No basis of a solution line is chosen.
-/

public section

open CategoryTheory Module LinearMap Function
open scoped TensorProduct

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A : CommAlgCat.{v} R} {x y : F.obj A}
    {M N V W : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W]
    (d : M →ₗ[A] N) (b : M →ₗ[A] V →ₗ[A] W)

/-- Over each test algebra, equality means that some solution of the
equations `d` acts by an isomorphism under `b` on an fppf cover. -/
def PresentsAgreement (x y : F.obj A) : Prop :=
  ∀ ⦃B : CommAlgCat.{v} R⦄ (f : A ⟶ B),
    letI : Algebra A B := f.hom.toRingHom.toAlgebra
    F.map f x = F.map f y ↔
      ∃ (T : Type v) (_ : CommRing T) (_ : Algebra B T) (_ : Algebra A T)
        (_ : IsScalarTower A B T), Module.FaithfullyFlat B T ∧ Algebra.FinitePresentation B T ∧
          ∃ t ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T t)

/-- Test a presentation on every affine point after base change. -/
theorem presentsAgreement_iff : d.PresentsAgreement b x y ↔
    ∀ ⦃B : CommAlgCat.{v} R⦄ (f : A ⟶ B),
      letI : Algebra A B := f.hom.toRingHom.toAlgebra
      F.map f x = F.map f y ↔
        ∃ (T : Type v) (_ : CommRing T) (_ : Algebra B T) (_ : Algebra A T)
          (_ : IsScalarTower A B T), Module.FaithfullyFlat B T ∧ Algebra.FinitePresentation B T ∧
            ∃ t ∈ ker (d.baseChange T), Bijective (b.baseChange₂ T t) :=
  Iff.rfl

variable {d b}
    [Module.Finite A M] [Projective A M] [Projective A N]
    [Module.Finite A V] [Module.Finite A W] [Projective A W] [FaithfulSMul A W]
    (h : d.PresentsAgreement b x y)
    (hd : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      finrank K (ker (d.baseChange K)) ≤ 1)
    (hb : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      ∀ t ∈ ker (d.baseChange K), t ≠ 0 → Bijective (b.baseChange₂ K t))

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "I" => TauCeti.fittingIdeal A (Dual A M ⧸ range d.dualMap) 0

include h hd hb

/-- If every geometric solution space has dimension at most one and every
nonzero geometric solution acts invertibly, the dual cokernel cuts out the
agreement locus over all test algebras. -/
theorem PresentsAgreement.isAgreementIdeal_fittingIdeal :
    F.IsAgreementIdeal U x y (I) := by
  constructor
  intro B f
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact (h f).trans (d.exists_fppf_bijective_baseChange₂_apply_iff_fittingIdeal_le_ker b B
    (fun K _ _ _ _ _ ↦ hd K) (fun K _ _ _ _ _ ↦ hb K))

end LinearMap
