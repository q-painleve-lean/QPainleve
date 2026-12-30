/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Cotangent

/-! # The action of endomorphisms on the first self-extensions of a point -/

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
local notation "m" => (maximalIdeal A)

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- A lift of the degree-zero scalar acts on the stalk by scalar multiplication. -/
private theorem skyscraperResidueFieldSelfExtAddEquiv_zero_eq_smul
    (a : Ext.{u} P P 0) {r : A}
    (hr : IsLocalRing.residue A r = skyscraperResidueFieldExtZeroEquiv p k a) :
    skyscraperResidueFieldSelfExtAddEquiv p 0 a = r • Ext.mk₀ (𝟙 K) := by
  refine ((m).extZeroQuotient_eq_smul_iff _ r).mpr ?_
  rw [skyscraperResidueFieldExtZeroEquiv_apply] at hr
  exact hr.trans ((m).extZeroQuotientEquiv_apply (A ⧸ m) _).symm

/-- Composition of endomorphisms of a point yields multiplication in its residue field. -/
@[simp] theorem skyscraperResidueFieldExtZeroEquiv_comp (a b : Ext.{u} P P 0) :
    skyscraperResidueFieldExtZeroEquiv p k (a.comp b rfl) =
      skyscraperResidueFieldExtZeroEquiv p k a * skyscraperResidueFieldExtZeroEquiv p k b := by
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (skyscraperResidueFieldExtZeroEquiv p k a)
  rw [skyscraperResidueFieldExtZeroEquiv_apply, skyscraperResidueFieldSelfExtAddEquiv_comp,
    skyscraperResidueFieldSelfExtAddEquiv_zero_eq_smul p k a hr, Ext.smul_comp,
    Ext.mk₀_id_comp, LinearEquiv.map_smul, ← hr, skyscraperResidueFieldExtZeroEquiv_apply]
  rfl

/-- Degree-zero self-extensions commute with every Yoneda class. -/
theorem ext_zero_comp_skyscraperResidueField_eq_comp_ext_zero
    {n : ℕ} (a : Ext.{u} P P 0) (b : Ext.{u} P P n) :
    a.comp b (zero_add n) = b.comp a (add_zero n) := by
  obtain ⟨r, hr⟩ := (m).exists_extZeroQuotient_eq_smul
    (skyscraperResidueFieldSelfExtAddEquiv p 0 a)
  apply (skyscraperResidueFieldSelfExtAddEquiv p n).injective
  rw [skyscraperResidueFieldSelfExtAddEquiv_comp, skyscraperResidueFieldSelfExtAddEquiv_comp]
  erw [hr, Ext.smul_comp, Ext.mk₀_id_comp, Ext.comp_smul, Ext.comp_mk₀_id]

/-- Precomposing a tangent vector by a point endomorphism multiplies it by
the associated residue scalar. -/
@[simp] theorem skyscraperResidueFieldExtOneEquiv_comp_of_first_deg_zero
    (a : Ext.{u} P P 0) (b : Ext.{u} P P 1) :
    skyscraperResidueFieldExtOneEquiv p k (a.comp b (zero_add 1)) =
      skyscraperResidueFieldExtZeroEquiv p k a • skyscraperResidueFieldExtOneEquiv p k b := by
  obtain ⟨r, hr⟩ := IsLocalRing.residue_surjective (skyscraperResidueFieldExtZeroEquiv p k a)
  rw [skyscraperResidueFieldExtOneEquiv_apply, skyscraperResidueFieldSelfExtAddEquiv_comp,
    skyscraperResidueFieldSelfExtAddEquiv_zero_eq_smul p k a hr, Ext.smul_comp,
    Ext.mk₀_id_comp, ← hr, skyscraperResidueFieldExtOneEquiv_apply]
  erw [LinearEquiv.map_smul]
  rfl

/-- The right action on tangent vectors is the same residue scalar multiplication. -/
@[simp] theorem skyscraperResidueFieldExtOneEquiv_comp_of_second_deg_zero
    (b : Ext.{u} P P 1) (a : Ext.{u} P P 0) :
    skyscraperResidueFieldExtOneEquiv p k (b.comp a (add_zero 1)) =
      skyscraperResidueFieldExtZeroEquiv p k a • skyscraperResidueFieldExtOneEquiv p k b := by
  rw [← ext_zero_comp_skyscraperResidueField_eq_comp_ext_zero,
    skyscraperResidueFieldExtOneEquiv_comp_of_first_deg_zero]

end AlgebraicGeometry.Scheme.Modules
