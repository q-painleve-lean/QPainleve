/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.FunctorOfPoints.AgreementIdeal.Fitting
public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Evaluation
public import QPainleve.RingTheory.FittingIdeal.Kernel.Flag.Local
import TauCeti.Algebra.Module.Generator.Projective

/-! # Agreement of objects with flags

The equations for the underlying objects and the additional evaluations
on the stages are kept separate. The geometric dimension and invertibility
tests only concern the original equations. The flag conditions may involve
different modules at different indices, for instance jets at distinct points.
-/

public section

open CategoryTheory Module LinearMap Function Submodule
open scoped TensorProduct

universe u v w

namespace LinearMap

variable {R : Type u} [CommRing R] {F : CommAlgCat.{v} R ⥤ Type w}
    {A : CommAlgCat.{v} R} {x y : F.obj A}
    {M N X Y ι : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    {V W : ι → Type*} [∀ i, AddCommMonoid (V i)] [∀ i, Module A (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module A (W i)]
    (d : M →ₗ[A] N) (a : M →ₗ[A] X →ₗ[A] Y) (b : ∀ i, M →ₗ[A] V i →ₗ[A] W i)
    (P : ∀ i, Submodule A (V i)) (Q : ∀ i, Submodule A (W i))

/-- The two points agree precisely when, fppf locally, one solution is
invertible under `a` and respects all the prescribed stages under `b`. -/
def PresentsFlaggedAgreement (x y : F.obj A) : Prop :=
  ∀ ⦃B : CommAlgCat.{v} R⦄ (f : A ⟶ B),
    letI : Algebra A B := f.hom.toRingHom.toAlgebra
    F.map f x = F.map f y ↔
      ∃ (T : Type v) (_ : CommRing T) (_ : Algebra B T) (_ : Algebra A T)
        (_ : IsScalarTower A B T), Module.FaithfullyFlat B T ∧ Algebra.FinitePresentation B T ∧
          ∃ t ∈ ker (d.baseChange T), Bijective (a.baseChange₂ T t) ∧
            ∀ i, ((P i).baseChange T).map ((b i).baseChange₂ T t) ≤ (Q i).baseChange T

/-- Test a presentation with flags over every algebra. -/
theorem presentsFlaggedAgreement_iff : d.PresentsFlaggedAgreement a b P Q x y ↔
    ∀ ⦃B : CommAlgCat.{v} R⦄ (f : A ⟶ B),
      letI : Algebra A B := f.hom.toRingHom.toAlgebra
      F.map f x = F.map f y ↔
        ∃ (T : Type v) (_ : CommRing T) (_ : Algebra B T) (_ : Algebra A T)
          (_ : IsScalarTower A B T), Module.FaithfullyFlat B T ∧ Algebra.FinitePresentation B T ∧
            ∃ t ∈ ker (d.baseChange T), Bijective (a.baseChange₂ T t) ∧
              ∀ i, ((P i).baseChange T).map ((b i).baseChange₂ T t) ≤ (Q i).baseChange T :=
  Iff.rfl

namespace PresentsFlaggedAgreement

variable {d a b P Q}
    [Module.Finite A M] [Projective A M] [Projective A N]
    [Module.Finite A X] [Module.Finite A Y] [Projective A Y] [FaithfulSMul A Y]
    [∀ i, Projective A (W i ⧸ Q i)]
    (h : d.PresentsFlaggedAgreement a b P Q x y)
    (hd : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      finrank K (ker (d.baseChange K)) ≤ 1)
    (ha : ∀ (K : Type v) [Field K] [IsAlgClosed K] [Algebra A K],
      ∀ t ∈ ker (d.baseChange K), t ≠ 0 → Bijective (a.baseChange₂ K t))

local notation "U" => forget₂ (CommAlgCat R) CommRingCat
local notation "I" => TauCeti.fittingIdeal A
  (Dual A M ⧸ (range d.dualMap ⊔ ⨆ i, inclusionRelations (b i) (P i) (Q i))) 0

include h hd ha

/-- The Fitting ideal with the flag relations cuts out agreement on every
test ring, including rings with nilpotents. -/
theorem isAgreementIdeal_fittingIdeal :
    F.IsAgreementIdeal U x y (I) := by
  constructor
  intro B f
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact (h f).trans (d.exists_fppf_bijective_map_le_iff_fittingIdeal_le_ker a b P Q B
    (fun K _ _ _ _ _ ↦ hd K) (fun K _ _ _ _ _ ↦ ha K))

/-- The two points agree precisely when a unique solution line induces a
twisted isomorphism carrying every source stage into the target stage. -/
theorem map_eq_iff_existsUnique_invertible {B : CommAlgCat.{v} R} (f : A ⟶ B) :
    letI : Algebra A B := f.hom.toRingHom.toAlgebra
    F.map f x = F.map f y ↔
      ∃! L : Submodule B (B ⊗[A] M), L ≤ ker (d.baseChange B) ∧ Module.Invertible B L ∧
        Bijective (TensorProduct.lift ((a.baseChange₂ B).comp L.subtype)) ∧
        ∀ i, map₂ ((b i).baseChange₂ B) L ((P i).baseChange B) ≤ (Q i).baseChange B := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  exact ((h.isAgreementIdeal_fittingIdeal hd ha).map_eq_iff f).trans
    (d.existsUnique_invertible_bijective_lift_map₂_le_iff a b P Q B
      (fun K _ _ _ _ _ ↦ hd K) (fun K _ _ _ _ _ ↦ ha K)).symm

/-- When another presentation forgets just the flags, agreement with
flags means agreement after forgetting and inclusion on the full kernel
over the new base. No generator need exist over this base. -/
theorem map_eq_iff_map_eq_and_map₂_le
    {G : CommAlgCat.{v} R ⥤ Type*} {x' y' : G.obj A} (hg : d.PresentsAgreement a x' y')
    {B : CommAlgCat.{v} R} (f : A ⟶ B) :
    letI : Algebra A B := f.hom.toRingHom.toAlgebra
    F.map f x = F.map f y ↔ G.map f x' = G.map f y' ∧
      ∀ i, map₂ ((b i).baseChange₂ B) (ker (d.baseChange B)) ((P i).baseChange B) ≤
        (Q i).baseChange B := by
  let : Algebra A B := f.hom.toRingHom.toAlgebra
  dsimp only
  rw [(h.isAgreementIdeal_fittingIdeal hd ha).map_eq_iff,
    (hg.isAgreementIdeal_fittingIdeal hd ha).map_eq_iff]
  exact d.fittingIdeal_sup_inclusionRelations_le_ker_iff b P Q B (fun K _ _ _ _ _ ↦ hd K)

end PresentsFlaggedAgreement

end LinearMap
