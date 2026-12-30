/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Self
public import QPainleve.Algebra.Category.ModuleCat.Ext.Quotient
import QPainleve.Algebra.Category.ModuleCat.Ext.ScalarTower

/-! # The residue field and the dual cotangent space as self-extensions -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "A" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField A)
local notation "P" => (skyscraperResidueField p)

open IsLocalRing
open scoped ModuleCat.Algebra
local notation "K" => (ModuleCat.of A κ)

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- Degree zero self-Ext is the residue field, by evaluation at one. -/
def skyscraperResidueFieldExtZeroEquiv : Ext.{u} P P 0 ≃ₗ[k] κ := by
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := K) (M := K) k 0
  exact (skyscraperResidueFieldSelfExtEquiv p k 0).trans
    ((show Ext.{u} K K 0 ≃ₗ[A] κ from
      (maximalIdeal A).extZeroQuotientEquiv (A ⧸ maximalIdeal A)).restrictScalars k)

/-- Degree one self-Ext is dual to the cotangent space of the local ring.
No choice of local parameter is involved. -/
def skyscraperResidueFieldExtOneEquiv :
    Ext.{u} P P 1 ≃ₗ[k] Module.Dual κ (CotangentSpace A) := by
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := K) (M := K) k 1
  exact (skyscraperResidueFieldSelfExtEquiv p k 1).trans
    ((show Ext.{u} K K 1 ≃ₗ[A] Module.Dual κ (CotangentSpace A) from
      ((maximalIdeal A).cotangentHomEquivExtOne (A ⧸ maximalIdeal A)).symm).restrictScalars k)

/-- The value of a degree-zero class is obtained by evaluating its map on
the residue field at one. -/
theorem skyscraperResidueFieldExtZeroEquiv_apply (a : Ext.{u} P P 0) :
    skyscraperResidueFieldExtZeroEquiv p k a =
      (Ext.linearEquiv₀ (R := A)
        (skyscraperResidueFieldSelfExtAddEquiv p 0 a)) (1 : κ) := by
  unfold skyscraperResidueFieldExtZeroEquiv
  rw [LinearEquiv.trans_apply, skyscraperResidueFieldSelfExtEquiv_apply]
  exact (maximalIdeal A).extZeroQuotientEquiv_apply (A ⧸ maximalIdeal A) _

@[simp] theorem skyscraperResidueFieldExtZeroEquiv_mk₀_id :
    skyscraperResidueFieldExtZeroEquiv p k (Ext.mk₀ (𝟙 P)) = 1 := by
  rw [skyscraperResidueFieldExtZeroEquiv_apply, skyscraperResidueFieldSelfExtAddEquiv_mk₀_id]
  erw [Ext.addEquiv₀_mk₀]
  rfl

/-- The inverse degree-zero comparison acts on the stalk by multiplication
by the given residue scalar. -/
@[simp] theorem skyscraperResidueFieldSelfExtAddEquiv_extZeroEquiv_symm_apply (r : κ) :
    skyscraperResidueFieldSelfExtAddEquiv p 0 ((skyscraperResidueFieldExtZeroEquiv p k).symm r) =
      Ext.mk₀ (ModuleCat.ofHom (LinearMap.mulLeft A r)) := by
  apply ((maximalIdeal A).extZeroQuotientEquiv (A ⧸ maximalIdeal A)).injective
  erw [Ideal.extZeroQuotientEquiv_apply, ← skyscraperResidueFieldExtZeroEquiv_apply p k,
    LinearEquiv.apply_symm_apply, Ideal.extZeroQuotientEquiv_mk₀]
  exact (mul_one r).symm

/-- The inverse sends a functional to the extension obtained by pushing out
the maximal ideal sequence along the induced linear map. -/
@[simp] theorem skyscraperResidueFieldSelfExtAddEquiv_extOneEquiv_symm_apply
    (φ : Module.Dual κ (CotangentSpace A)) :
    skyscraperResidueFieldSelfExtAddEquiv p 1 ((skyscraperResidueFieldExtOneEquiv p k).symm φ) =
      (maximalIdeal A).cotangentHomEquivExtOne (A ⧸ maximalIdeal A) φ := by
  rw [← skyscraperResidueFieldSelfExtEquiv_apply p k]
  unfold skyscraperResidueFieldExtOneEquiv
  rw [LinearEquiv.symm_trans_apply, LinearEquiv.apply_symm_apply]
  rfl

local notation "m" => (maximalIdeal A)

/-- The first comparison uses the dual conormal map on the stalk. -/
theorem skyscraperResidueFieldExtOneEquiv_apply (a : Ext.{u} P P 1) :
    skyscraperResidueFieldExtOneEquiv p k a =
      ((m).cotangentHomEquivExtOne (A ⧸ m)).symm (skyscraperResidueFieldSelfExtAddEquiv p 1 a) := by
  exact ((m).cotangentHomEquivExtOne (A ⧸ m)).eq_symm_apply.mpr (by
    rw [← skyscraperResidueFieldSelfExtAddEquiv_extOneEquiv_symm_apply p k,
      LinearEquiv.symm_apply_apply])

end AlgebraicGeometry.Scheme.Modules
