/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Ext.Skyscraper
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Target
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.ResidueField
public import Mathlib.RingTheory.RegularLocalRing.Defs
import QPainleve.Algebra.Category.ModuleCat.Ext.RegularRing

/-!
# Higher Ext at regular points

The projective dimension bound over the local ring controls Ext from a closed
point into any quasi-coherent module and Ext into arbitrary skyscrapers.
-/

public section

open CategoryTheory CategoryTheory.Abelian

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Ext from a regular closed point vanishes above the dimension of its local ring. -/
theorem subsingleton_ext_skyscraperResidueField_of_ringKrullDim_lt
    {X : Scheme.{u}} [IsLocallyNoetherian X] {x : X} (hx : IsClosed ({x} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk x)] (M : X.Modules) [M.IsQuasicoherent]
    {n : ℕ} (hn : ringKrullDim (X.presheaf.stalk x) < n) :
    Subsingleton (Ext.{u} (skyscraperResidueField x) M n) := by
  refine (skyscraperResidueFieldExtAddEquiv hx M n).toEquiv.subsingleton_congr.mpr ?_
  exact ModuleCat.subsingleton_ext_of_ringKrullDim_lt _ _ hn

variable {X : Scheme.{u}} (p : X)

local notation "A" => (X.presheaf.stalk p)
local notation "P" => (skyscraperResidueField p)

/-- Ext into any skyscraper at a regular point vanishes above the local dimension.
The source is arbitrary and the point need not be closed. -/
theorem subsingleton_ext_of_iso_skyscraper_of_ringKrullDim_lt
    [IsRegularLocalRing A] (M : X.Modules) {N : X.Modules}
    {V : Type u} [AddCommGroup V] [inst : Module A V]
    (e : N ≅ @TauCeti.SheafOfModules.skyscraper X X.sheaf p V _ inst)
    {n : ℕ} (hn : ringKrullDim A < n) :
    Subsingleton (Ext.{u} M N n) := by
  refine (Equiv.ofBijective _ (mapExt_linearStalkFunctor_bijective_of_iso_skyscraper
    p M e n)).subsingleton_congr.mpr ?_
  exact ModuleCat.subsingleton_ext_of_ringKrullDim_lt _ _ hn

/-- Products of two first self-extensions at a regular point of dimension at most one vanish. -/
@[simp] theorem ext_one_comp_ext_one_skyscraperResidueField_eq_zero
    [IsRegularLocalRing A] (hd : ringKrullDim A < 2)
    (a b : Ext.{u} P P 1) : a.comp b (show 1 + 1 = 2 from rfl) = 0 := by
  have := subsingleton_ext_of_iso_skyscraper_of_ringKrullDim_lt p P
    (skyscraperResidueFieldIsoSkyscraper p) (n := 2) (by simpa using hd)
  exact Subsingleton.elim _ _

end AlgebraicGeometry.Scheme.Modules
