/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.Ideal.CotangentHom
public import TauCeti.Algebra.Category.ModuleCat.Quotient
public import TauCeti.Algebra.Homology.Ext.Presentation
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Ideal.Quotient.Defs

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
    (I.quotientLinearMapEquivTorsionBySet M).trans <|
      (LinearEquiv.ofEq (Submodule.torsionBySet R M I) ⊤
        ((Module.isTorsionBySet_iff_torsionBySet_eq_top (I : Set R)).mp
          (I.isTorsionBySet_of_isScalarTower M))).trans Submodule.topEquiv

theorem extZeroQuotientEquiv_apply (a : Ext.{u} Q N 0) :
    I.extZeroQuotientEquiv M a = (Ext.linearEquiv₀ (R := R) a) (1 : R ⧸ I) := by
  exact I.coe_quotientLinearMapEquivTorsionBySet_apply M
    (homLinearEquiv (S := R) (Ext.linearEquiv₀ (R := R) a))

/-- The extension corresponding to an element sends each quotient scalar to
its action on that element. -/
@[simp] theorem linearEquiv₀_extZeroQuotientEquiv_symm_apply (m : M) :
    Ext.linearEquiv₀ (R := R) ((I.extZeroQuotientEquiv M).symm m) =
      ofHom ((Algebra.lsmul R (R ⧸ I) M).toLinearMap.flip m) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  change (Ext.linearEquiv₀ (R := R) ((I.extZeroQuotientEquiv M).symm m)).hom
    (Ideal.Quotient.mk I r) = Ideal.Quotient.mk I r • m
  rw [TauCeti.map_idealQuotient_mk_eq_smul_map_one, TauCeti.quotient_mk_smul_of_isScalarTower,
    ← extZeroQuotientEquiv_apply, LinearEquiv.apply_symm_apply]

@[simp] theorem extZeroQuotientEquiv_mk₀ (f : Q ⟶ N) :
    I.extZeroQuotientEquiv M (Ext.mk₀ f) = f (1 : R ⧸ I) := by
  rw [extZeroQuotientEquiv_apply]
  exact congrArg (fun g : Q ⟶ N ↦ g (1 : R ⧸ I)) (Ext.addEquiv₀_mk₀ f)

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
      exact I.isTorsionBySet_of_isScalarTower M (x := _) (a := x)

@[simp] theorem cotangentHomEquivExtOne_apply (f : I.Cotangent →ₗ[R ⧸ I] M) :
    I.cotangentHomEquivExtOne M f =
      I.shortExact_quotientShortComplex.extClass.comp
        (Ext.mk₀ (ofHom (I.cotangentHomEquiv M f))) (add_zero 1) := by
  exact TauCeti.homBoundary_apply R I.shortExact_quotientShortComplex N
    (ofHom (I.cotangentHomEquiv M f))

/-- The pushout of the quotient sequence along a map out of the ideal
corresponds to that map descended to the conormal module. -/
@[simp] theorem cotangentHomEquivExtOne_symm_extClass_comp_mk₀ (g : I →ₗ[R] M) :
    (I.cotangentHomEquivExtOne M).symm
      (I.shortExact_quotientShortComplex.extClass.comp (Ext.mk₀ (ofHom g)) (add_zero 1)) =
      (I.cotangentHomEquiv M).symm g := by
  rw [LinearEquiv.symm_apply_eq, cotangentHomEquivExtOne_apply, LinearEquiv.apply_symm_apply]

end Ideal
