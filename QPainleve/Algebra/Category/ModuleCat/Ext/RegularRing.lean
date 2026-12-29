/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

/-! # Ext above the dimension of a regular ring -/

public section

open CategoryTheory CategoryTheory.Abelian

universe u v

/-- All Ext groups above the Krull dimension of a regular ring vanish,
without a finiteness assumption on either module. -/
theorem ModuleCat.subsingleton_ext_of_ringKrullDim_lt
    {R : Type u} [CommRing R] [IsRegularRing R] [Small.{v} R] (M N : ModuleCat.{v} R)
    {n : ℕ} (hn : ringKrullDim R < n) :
    Subsingleton (Ext.{v} M N n) := by
  have := projectiveDimension_lt_iff.mp (M.projectiveDimension_le_ringKrullDim.trans_lt hn)
  exact HasProjectiveDimensionLT.subsingleton _ n n le_rfl _
