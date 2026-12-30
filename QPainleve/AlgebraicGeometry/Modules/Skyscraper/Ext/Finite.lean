/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Self
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Orthogonal
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import TauCeti.RingTheory.LocalRing.ResidueField.Quotient
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import QPainleve.CategoryTheory.Triangulated.TStructure.PointDuality

/-! # Finiteness of point extensions at a Noetherian stalk -/

public section

open CategoryTheory CategoryTheory.Abelian DerivedCategory IsLocalRing

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} (p : X) (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

local notation "R" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField R)
local notation "P" => (skyscraperResidueField p)

open scoped ModuleCat.Algebra

/-- For a Noetherian stalk with module-finite residue field, self-extensions
are finite over the base in every degree, even at a singularity. -/
theorem moduleFinite_selfExt_skyscraperResidueField [IsNoetherianRing R]
    [Module.Finite k κ] (n : ℕ) : Module.Finite k (Ext.{u} P P n) := by
  let K := ModuleCat.of R κ
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := K) (M := K) k n
  have ht : Module.IsTorsionBySet R (Ext.{u} K K n) (maximalIdeal R) := by
    intro x r
    refine Ext.smul_eq_zero_of_smul_id_eq_zero ?_ x
    ext y
    exact ResidueField.smul_eq_zero_of_mem_maximalIdeal r.property y
  let : Module κ (Ext.{u} K K n) := ht.module
  have : IsScalarTower R κ (Ext.{u} K K n) := ht.isScalarTower
  have : IsScalarTower k κ (Ext.{u} K K n) := ht.isScalarTower
  have : Module.Finite κ (Ext.{u} K K n) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite k (Ext.{u} K K n) := Module.Finite.trans κ _
  exact Module.Finite.equiv (skyscraperResidueFieldSelfExtEquiv p k n).symm

variable [HasDerivedCategory.{w} X.Modules]

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "D" => (Functor.obj F P)
local notation "E" q => (Functor.obj F (skyscraperResidueField q))

/-- A Noetherian stalk with module-finite residue field gives finite shifted
Hom modules to any point, with no bound on the local dimension. -/
theorem moduleFinite_hom_skyscraperResidueField_shift
    [IsNoetherianRing R] [Module.Finite k κ] (q : X) (i : ℤ) :
    Module.Finite k (D ⟶ (E q)⟦i⟧) := by
  by_cases h : p = q
  · subst q
    obtain hi | hi := lt_or_ge i 0
    · have : Subsingleton (D ⟶ (D)⟦i⟧) :=
        (𝟭 (DerivedCategory X.Modules)).subsingleton_hom_shift_obj_of_lt
          (X := D) (Y := D) TStructure.t 0 0 i (by lia)
      infer_instance
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
    have := moduleFinite_selfExt_skyscraperResidueField p k n
    exact Module.Finite.equiv (Ext.homLinearEquiv.{w, u} (n := n))
  have := subsingleton_hom_skyscraperResidueField_shift_of_ne h i
  infer_instance

end AlgebraicGeometry.Scheme.Modules
