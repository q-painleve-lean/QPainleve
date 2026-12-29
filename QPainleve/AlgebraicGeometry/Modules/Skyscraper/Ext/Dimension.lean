/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Dimensions of the first self-extensions of a point -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField R)
local notation "P" => (skyscraperResidueField p)

open IsLocalRing

variable (k : Type u) [Field k] [X.Over (Spec (CommRingCat.of k))]

local notation "d" => (Scheme.Hom.residueDegree (X ↘ Spec (CommRingCat.of k)) p)

/-- The dimension of the endomorphism space is the residue degree. -/
theorem finrank_ext_zero_skyscraperResidueField :
    Module.finrank k (Ext.{u} P P 0) = d := by
  rw [(skyscraperResidueFieldExtZeroEquiv p k).finrank_eq]
  exact (X.residueDegree_over_eq_finrank p).symm

/-- The first self-extension space counts the tangent directions at the point,
weighted by the residue degree. -/
theorem finrank_ext_one_skyscraperResidueField :
    Module.finrank k (Ext.{u} P P 1) = d * Module.finrank κ (CotangentSpace R) := by
  rw [(skyscraperResidueFieldExtOneEquiv p k).finrank_eq, ← Module.finrank_mul_finrank k κ,
    Subspace.dual_finrank_eq]
  exact congrArg (· * Module.finrank κ (CotangentSpace R))
    (X.residueDegree_over_eq_finrank p).symm

/-- At a regular point the local dimension replaces the embedding dimension. -/
theorem finrank_ext_one_skyscraperResidueField_of_regular
    [IsRegularLocalRing R] {n : ℕ} (hn : ringKrullDim R = n) :
    Module.finrank k (Ext.{u} P P 1) = d * n := by
  rw [finrank_ext_one_skyscraperResidueField]
  congr 1
  exact_mod_cast ((IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance).trans hn

/-- At a point with finite residue field extension, the weighted dimension
in degree one detects whether the local ring is regular. -/
theorem isRegularLocalRing_iff_finrank_ext_one_skyscraperResidueField
    [IsNoetherianRing R] [Module.Finite k κ] {n : ℕ} (hn : ringKrullDim R = n) :
    IsRegularLocalRing R ↔ Module.finrank k (Ext.{u} P P 1) = d * n := by
  have hd : 0 < d := by
    rw [X.residueDegree_over_eq_finrank]
    exact (show 0 < Module.finrank k κ from Module.finrank_pos)
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, hn, finrank_ext_one_skyscraperResidueField,
    Nat.mul_right_inj hd.ne']
  norm_cast

/-- Finite residue degree gives a finite endomorphism space. -/
theorem moduleFinite_ext_zero_skyscraperResidueField [Module.Finite k κ] :
    Module.Finite k (Ext.{u} P P 0) :=
  Module.Finite.equiv (skyscraperResidueFieldExtZeroEquiv p k).symm

/-- Finiteness of the cotangent space and residue degree suffices for finiteness
of the first self-extension space. -/
theorem moduleFinite_ext_one_skyscraperResidueField [Module.Finite k κ]
    [Module.Finite κ (CotangentSpace R)] : Module.Finite k (Ext.{u} P P 1) := by
  have : Module.Finite k (Module.Dual κ (CotangentSpace R)) :=
    Module.Finite.trans κ _
  exact Module.Finite.equiv (skyscraperResidueFieldExtOneEquiv p k).symm

end AlgebraicGeometry.Scheme.Modules
