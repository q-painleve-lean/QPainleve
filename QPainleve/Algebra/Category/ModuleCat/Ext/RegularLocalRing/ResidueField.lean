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

For every proper quotient of the local ring the top Ext is a line over
the residue field. We record the comparison as modules over the base
without any rationality or separability hypothesis.
-/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat
open scoped ModuleCat.Algebra

universe u

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] {d : ℕ}

local notation "κ" => ResidueField R

variable (k : Type*) [CommRing k] [Algebra k R]

/-- Top Ext into any proper quotient after restricting scalars to the base. -/
theorem nonempty_linearEquiv_ext_residueField_quotient_restrictScalars
    (hd : ringKrullDim R = d) {J : Ideal R} (hJ : J ≤ maximalIdeal R) :
    Nonempty (Ext.{u} (of R κ) (of R (R ⧸ J)) d ≃ₗ[k] κ) := by
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := of R κ) (M := of R (R ⧸ J)) k d
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField_quotient hd hJ
  let a : Ext.{u} (of R κ) (of R (R ⧸ J)) d ≃ₗ[R] κ := e
  exact ⟨a.restrictScalars k⟩

/-- Top Ext into the local ring is isomorphic to the residue field. -/
theorem nonempty_linearEquiv_ext_residueField (hd : ringKrullDim R = d) :
    Nonempty (Ext.{u} (of R κ) (of R R) d ≃ₗ[k] κ) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField_quotient_restrictScalars k hd bot_le
  let f : of R R ≅ of R (R ⧸ (⊥ : Ideal R)) :=
    (AlgEquiv.quotientBot R R).symm.toLinearEquiv.toModuleIso
  exact ⟨(TauCeti.extLinearEquivOfIso k (Iso.refl _) f d).trans e⟩

end IsRegularLocalRing
