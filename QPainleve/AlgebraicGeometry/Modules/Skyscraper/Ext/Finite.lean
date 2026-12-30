/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Stalk.Scalar
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Orthogonal
import QPainleve.Algebra.Category.ModuleCat.Ext.ScalarTower
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
import Mathlib.RingTheory.Ideal.Colon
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

/-- Ext into a residue field skyscraper is finite over the base in every degree
if the source stalk is finite over its Noetherian local ring and the residue
field is finite over the base. -/
theorem moduleFinite_ext_to_skyscraperResidueField [IsNoetherianRing R]
    [Module.Finite k κ] (M : X.Modules) [Module.Finite R ((linearStalkFunctor p).obj M)]
    (n : ℕ) : Module.Finite k (Ext.{u} M P n) := by
  let V := (linearStalkFunctor p).obj M
  let K := ModuleCat.of R κ
  have := Ext.isScalarTower_moduleCat.{u, u, u} (N := V) (M := K) k n
  have hK : maximalIdeal R ≤ Module.annihilator R K := le_of_eq Ideal.annihilator_quotient.symm
  have ht : Module.IsTorsionBySet R (Ext.{u} V K n) (maximalIdeal R) :=
    fun x r ↦ Ext.smul_eq_zero_of_mem_annihilator_right (hK r.property) x
  let : Module κ (Ext.{u} V K n) := ht.module
  have : IsScalarTower R κ (Ext.{u} V K n) := ht.isScalarTower
  have : IsScalarTower k κ (Ext.{u} V K n) := ht.isScalarTower
  have : Module.Finite κ (Ext.{u} V K n) := Module.Finite.of_restrictScalars_finite R _ _
  have : Module.Finite k (Ext.{u} V K n) := Module.Finite.trans κ _
  let e := LinearEquiv.ofBijective ((linearStalkFunctor p).mapExtLinearMap k M P n)
    (mapExt_linearStalkFunctor_bijective_of_iso_skyscraper p M
      (skyscraperResidueFieldIsoSkyscraper p) n)
  exact Module.Finite.equiv (e.trans (TauCeti.extLinearEquivOfIso k (Iso.refl V)
    (skyscraperResidueFieldStalkLinearEquiv p).toModuleIso n)).symm

/-- At a Noetherian stalk with module-finite residue field, self-extensions
are finite over the base even at a singularity. -/
theorem moduleFinite_selfExt_skyscraperResidueField [IsNoetherianRing R]
    [Module.Finite k κ] (n : ℕ) : Module.Finite k (Ext.{u} P P n) := by
  have : Module.Finite R ((linearStalkFunctor p).obj P) :=
    Module.Finite.equiv (skyscraperResidueFieldStalkLinearEquiv p).symm
  exact moduleFinite_ext_to_skyscraperResidueField p k P n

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
