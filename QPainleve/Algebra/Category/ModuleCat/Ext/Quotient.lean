/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Ideal.CotangentHom
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Linear
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.Algebra.Category.ModuleCat.Ext.Basic

/-! # Ext in low degrees from a quotient to a module over it -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian ModuleCat

universe u

namespace Ideal

variable {R : Type u} [CommRing R] (I : Ideal R)
  (M : Type u) [AddCommGroup M] [Module R M] [Module (R ⧸ I) M] [IsScalarTower R (R ⧸ I) M]

local notation "Q" => (of R (R ⧸ I))
local notation "N" => (of R M)

/-- Evaluation at one identifies degree zero Ext out of the quotient with the target. -/
def extZeroQuotientEquiv : Ext.{u} Q N 0 ≃ₗ[R] M :=
  Ext.linearEquiv₀.trans <| homLinearEquiv.trans <|
    (LinearMap.extendScalarsOfSurjectiveEquiv
      (show Function.Surjective (algebraMap R (R ⧸ I)) from Quotient.mk_surjective)).trans
        (LinearMap.ringLmapEquivSelf (R ⧸ I) R M)

theorem extZeroQuotientEquiv_apply (a : Ext.{u} Q N 0) :
    I.extZeroQuotientEquiv M a = (Ext.linearEquiv₀ (R := R) a) (1 : R ⧸ I) := by rfl

@[simp] theorem extZeroQuotientEquiv_mk₀ (f : Q ⟶ N) :
    I.extZeroQuotientEquiv M (Ext.mk₀ f) = f (1 : R ⧸ I) := by
  rw [extZeroQuotientEquiv_apply, Ext.linearEquiv₀_mk₀]

/-- Exactly the lifts of the scalar obtained by evaluation at one give the
original degree-zero endomorphism. -/
theorem extZeroQuotient_eq_smul_iff (a : Ext.{u} Q Q 0) (r : R) :
    a = r • Ext.mk₀ (𝟙 Q) ↔ Quotient.mk I r = I.extZeroQuotientEquiv (R ⧸ I) a := by
  rw [← (I.extZeroQuotientEquiv (R ⧸ I)).injective.eq_iff, map_smul,
    extZeroQuotientEquiv_mk₀]
  change _ = Quotient.mk I r * 1 ↔ _
  rw [mul_one, eq_comm]

/-- Every degree-zero endomorphism of a cyclic quotient acts by a scalar. -/
theorem exists_extZeroQuotient_eq_smul (a : Ext.{u} Q Q 0) :
    ∃ r : R, a = r • Ext.mk₀ (𝟙 Q) := by
  simp_rw [I.extZeroQuotient_eq_smul_iff]
  exact Quotient.mk_surjective _

/-- The extension associated to a conormal map is the pushout of the quotient
sequence. Restrictions of maps from the ring vanish since `I` kills the target. -/
def cotangentHomEquivExtOne :
    (I.Cotangent →ₗ[R ⧸ I] M) ≃ₗ[R] Ext.{u} Q N 1 :=
  (I.cotangentHomEquiv M).trans <| homLinearEquiv.symm.trans <|
    LinearEquiv.ofBijective (TauCeti.homBoundary R I.shortExact_quotientShortComplex N) <| by
      have : Projective I.quotientShortComplex.X₂ :=
        inferInstanceAs (Projective (of R R))
      apply TauCeti.homBoundary_bijective
      intro g
      ext x
      change g (x : R) = (0 : M)
      rw [show (x : R) = (x : R) • (1 : R) by simp, map_smul]
      exact I.smul_eq_zero_of_quotient_module M x.property _

@[simp] theorem cotangentHomEquivExtOne_apply (f : I.Cotangent →ₗ[R ⧸ I] M) :
    I.cotangentHomEquivExtOne M f =
      I.shortExact_quotientShortComplex.extClass.comp
        (Ext.mk₀ (ofHom (I.cotangentHomEquiv M f))) (add_zero 1) := by
  exact TauCeti.homBoundary_apply R I.shortExact_quotientShortComplex N
    (ofHom (I.cotangentHomEquiv M f))

end Ideal
