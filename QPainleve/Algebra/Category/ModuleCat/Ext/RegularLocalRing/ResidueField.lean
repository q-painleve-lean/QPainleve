/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.Basic
import QPainleve.Algebra.Category.ModuleCat.Ext.ScalarTower

/-!
# Top Ext at a regular point over a base ring

For both the local ring and its residue field the top Ext is a line over
the residue field. We record the comparison as modules over the base
without any rationality or separability hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat Pointwise
open scoped ModuleCat.Algebra

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ}

local notation "κ" => ResidueField R

variable (k : Type*) [CommRing k] [Algebra k R]

/-- Top Ext into the local ring is isomorphic to the residue field. -/
theorem nonempty_linearEquiv_ext_residueField (hd : ringKrullDim R = d) :
    Nonempty (Ext.{u} (of R κ) (of R R) d ≃ₗ[k] κ) := by
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := of R κ) (M := of R R) k d
  have : IsSimpleModule R (Ext.{u} (of R κ) (of R R) d) := isSimpleModule_ext_residueField hd
  have := IsSimpleModule.nontrivial R (Ext.{u} (of R κ) (of R R) d)
  obtain ⟨η, hη⟩ := exists_ne (0 : Ext.{u} (of R κ) (of R R) d)
  let e : (R ⧸ (maximalIdeal R • (⊤ : Ideal R))) ≃ₗ[R] κ :=
    Submodule.quotEquivOfEq _ _ (Ideal.mul_top _)
  let a : Ext.{u} (of R κ) (of R R) d ≃ₗ[R] κ := (fiberEquivExt hd hη (of R R)).symm.trans e
  exact ⟨a.restrictScalars k⟩

/-- The residue field is isomorphic to its top self-Ext. -/
theorem nonempty_linearEquiv_ext_residueField_self (hd : ringKrullDim R = d) :
    Nonempty (Ext.{u} (of R κ) (of R κ) d ≃ₗ[k] κ) := by
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := of R κ) (M := of R κ) k d
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField_quotient hd le_rfl
  let a : Ext.{u} (of R κ) (of R κ) d ≃ₗ[R] κ := e
  exact ⟨a.restrictScalars k⟩

end IsRegularLocalRing
