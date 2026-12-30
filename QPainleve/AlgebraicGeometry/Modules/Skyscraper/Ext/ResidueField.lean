/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Target
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
public import QPainleve.AlgebraicGeometry.Modules.Stalk.Scalar
import TauCeti.Algebra.Homology.Ext.Basic

/-! # Extensions into the residue field skyscraper -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField R)
local notation "P" => (skyscraperResidueField p)

open scoped ModuleCat.Algebra

local notation "K" => (ModuleCat.of R κ)

local notation "e" => (LinearEquiv.toModuleIso (skyscraperResidueFieldStalkLinearEquiv p))

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]
    (M : X.Modules) {V : ModuleCat.{u} (X.presheaf.stalk p)} (i : (linearStalkFunctor p).obj M ≅ V)

/-- Given an identification of the source stalk with `V`, taking the stalk
computes Ext into the point as Ext from `V` into its residue field, linearly
over the base ring. -/
def extToSkyscraperResidueFieldEquivOfStalkIso (n : ℕ) :
    Ext.{u} M P n ≃ₗ[k] Ext.{u} V K n :=
  (LinearEquiv.ofBijective ((linearStalkFunctor p).mapExtLinearMap k M P n)
    (mapExt_linearStalkFunctor_bijective_of_iso_skyscraper p M
      (skyscraperResidueFieldIsoSkyscraper p) n)).trans
      (TauCeti.extLinearEquivOfIso k i e n)

@[simp] theorem extToSkyscraperResidueFieldEquivOfStalkIso_apply (n : ℕ) (a : Ext.{u} M P n) :
    extToSkyscraperResidueFieldEquivOfStalkIso p k M i n a =
      (Ext.mk₀ i.inv).comp
        ((a.mapExactFunctor (linearStalkFunctor p)).comp (Ext.mk₀ (e).hom) (add_zero n))
        (zero_add n) :=
  TauCeti.extLinearEquivOfIso_apply k i e n _

end AlgebraicGeometry.Scheme.Modules
