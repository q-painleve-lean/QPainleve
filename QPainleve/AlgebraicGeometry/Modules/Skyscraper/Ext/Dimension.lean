/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Cotangent
public import Mathlib.RingTheory.RegularLocalRing.Defs

/-! # Finrank of self-extensions of a point in degrees zero and one -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X)

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField R)
local notation "P" => (skyscraperResidueField p)

open IsLocalRing

section

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- A module-finite residue field gives a finite endomorphism space. -/
theorem moduleFinite_ext_zero_skyscraperResidueField [Module.Finite k κ] :
    Module.Finite k (Ext.{u} P P 0) :=
  Module.Finite.equiv (skyscraperResidueFieldExtZeroEquiv p k).symm

/-- A module-finite residue field and a finite-dimensional cotangent space
give a finitely generated first self-extension space. -/
theorem moduleFinite_ext_one_skyscraperResidueField [Module.Finite k κ]
    [Module.Finite κ (CotangentSpace R)] : Module.Finite k (Ext.{u} P P 1) := by
  have : Module.Finite k (Module.Dual κ (CotangentSpace R)) :=
    Module.Finite.trans κ _
  exact Module.Finite.equiv (skyscraperResidueFieldExtOneEquiv p k).symm

end

variable (k : Type u) [Field k] [X.Over (Spec (CommRingCat.of k))]

local notation "d" => (Scheme.Hom.residueDegree (X ↘ Spec (CommRingCat.of k)) p)

/-- The endomorphism space has finrank equal to the residue degree. This computes
its dimension over the base field when the residue extension is finite. For an
infinite extension the finrank is zero even though the identity is nonzero. -/
theorem finrank_ext_zero_skyscraperResidueField :
    Module.finrank k (Ext.{u} P P 0) = d := by
  rw [(skyscraperResidueFieldExtZeroEquiv p k).finrank_eq]
  exact (X.residueDegree_over_eq_finrank p).symm

/-- The finrank of the first self-extension space is the residue degree times
the cotangent finrank. This gives its dimension over the base field when the
residue extension is finite and the cotangent space is finite-dimensional
over the residue field. -/
theorem finrank_ext_one_skyscraperResidueField :
    Module.finrank k (Ext.{u} P P 1) = d * Module.finrank κ (CotangentSpace R) := by
  rw [(skyscraperResidueFieldExtOneEquiv p k).finrank_eq, ← Module.finrank_mul_finrank k κ,
    Subspace.dual_finrank_eq]
  exact congrArg (· * Module.finrank κ (CotangentSpace R))
    (X.residueDegree_over_eq_finrank p).symm

/-- At a regular point the local dimension replaces the embedding dimension. -/
theorem finrank_ext_one_skyscraperResidueField_of_regular
    [IsRegularLocalRing R] :
    Module.finrank k (Ext.{u} P P 1) = d * ((ringKrullDim R).unbotD 0).toNat := by
  rw [finrank_ext_one_skyscraperResidueField]
  rw [← (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance]
  simp

/-- At a point with finite residue field extension, the weighted dimension
in degree one detects whether the local ring is regular. -/
theorem isRegularLocalRing_iff_finrank_ext_one_skyscraperResidueField
    [IsNoetherianRing R] [Module.Finite k κ] :
    IsRegularLocalRing R ↔
      Module.finrank k (Ext.{u} P P 1) = d * ((ringKrullDim R).unbotD 0).toNat := by
  have hd : 0 < d := by
    rw [X.residueDegree_over_eq_finrank]
    exact (show 0 < Module.finrank k κ from Module.finrank_pos)
  have hn : ringKrullDim R = (((ringKrullDim R).unbotD 0).toNat : ℕ) := by
    rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, WithBot.unbotD_coe,
      ← WithBot.coe_natCast, ENat.natCast_toNat (Ideal.height_ne_top
        Ideal.IsPrime.ne_top')]
  rw [IsRegularLocalRing.iff_finrank_cotangentSpace, finrank_ext_one_skyscraperResidueField,
    Nat.mul_right_inj hd.ne']
  nth_rw 1 [hn]
  norm_cast

end AlgebraicGeometry.Scheme.Modules
