/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.ResidueField
import QPainleve.CategoryTheory.Linear.Shift
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Category.ModuleCat.SpanSingleton
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The trace pairing on the shifted regular module -/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat DerivedCategory
open CategoryTheory.Linear
open scoped ModuleCat.Algebra

universe u w

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  {k : Type*} [Field k] [Algebra k R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] {d : ℕ}

local notation "κ" => ResidueField R
local notation "F" => singleFunctor (ModuleCat R) (0 : ℤ)
local notation "P" => (Functor.obj F (of R κ))
local notation "B" => (Functor.obj F (of R R))

variable (hd : ringKrullDim R = d)
include hd

/-- Any nonzero class with values in the local ring admits a
postcomposition on which the given functional does not vanish. -/
theorem injective_flip_compPairing_shift
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) :
    Function.Injective (compPairing τ ((B)⟦(d : ℤ)⟧)).flip := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro g hg
  by_contra hn
  obtain ⟨η, rfl⟩ :=
    (Ext.homEquiv.{w, u} (X := of R κ) (Y := of R R) (n := d)).surjective g
  have hη : η ≠ 0 := by
    rintro rfl
    exact hn (Ext.zero_hom _ _ _)
  apply hτ
  ext f
  obtain ⟨β, rfl⟩ :=
    (Ext.homEquiv.{w, u} (X := of R κ) (Y := of R κ) (n := d)).surjective f
  obtain ⟨x, hx⟩ := (surjective_extSectionMap_and_ker_eq hd hη (of R κ)).1 β
  erw [Ext.extSectionMap_apply] at hx
  change τ β.hom = 0
  erw [← hx, Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  simpa only [LinearMap.flip_apply, compPairing_apply, LinearMap.zero_apply] using
    LinearMap.congr_fun hg (((F).map (ofHom (LinearMap.toSpanSingleton R (of R κ) x)))⟦(d : ℤ)⟧')

/-- Finiteness of the residue extension upgrades the generator pairing
to duality over the base field. -/
theorem bijective_compPairing_shift [Module.Finite k κ]
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) :
    Function.Bijective (compPairing τ ((B)⟦(d : ℤ)⟧)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField k hd
  let a : (P ⟶ (B)⟦(d : ℤ)⟧) ≃ₗ[k] κ := Ext.homLinearEquiv.symm.trans e
  let b₁ : (B ⟶ P) ≃ₗ[k] κ := by
    let e := ((F).homLinearEquiv k (of R R) (of R κ)).symm
    letI : Module k (of R R ⟶ of R κ) := homModule _ _
    let g := homSelfLinearEquiv R (of R κ)
    exact e.trans
      { toAddEquiv := g.toAddEquiv
        map_smul' c f := by
          change g (algebraMap k R c • f) = c • (g f : κ)
          rw [map_smul]
          exact IsScalarTower.algebraMap_smul R c (g f : κ) }
  let b : ((B)⟦(d : ℤ)⟧ ⟶ (P)⟦(d : ℤ)⟧) ≃ₗ[k] κ :=
    ((shiftFunctor _ (d : ℤ)).homLinearEquiv k B P).symm.trans b₁
  have := Module.Finite.equiv a.symm
  have := Module.Finite.equiv b.symm
  apply LinearMap.flip_bijective_iff₁.mp
  have h := injective_flip_compPairing_shift hd hτ
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [Subspace.dual_finrank_eq, a.finrank_eq, b.finrank_eq]

/-- The trace pairing on the regular module is perfect in all degrees.
Away from degree `d` both sides vanish. -/
theorem hasTraceDuality_regularModule [Module.Finite k κ]
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) :
    hasTraceDuality τ B := by
  rw [hasTraceDuality_iff]
  intro n
  by_cases hn : n = (d : ℤ)
  · subst n
    exact bijective_compPairing_shift hd hτ
  have : Subsingleton (P ⟶ (B)⟦n⟧) := by
    obtain hneg | hpos := lt_or_ge n 0
    · have := TStructure.t.isGE_shift B 0 n (-n)
      exact ⟨fun f g ↦ (TStructure.t.zero f 0 (-n)).trans (TStructure.t.zero g 0 (-n)).symm⟩
    obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have : Subsingleton (Ext.{u} (of R κ) (of R R) i) :=
      subsingleton_ext_residueField_of_ne hd (i := i) (by lia)
    exact (Ext.homEquiv.{w, u} (X := of R κ) (Y := of R R) (n := i)).surjective.subsingleton
  have : Subsingleton (B ⟶ (P)⟦(d : ℤ) - n⟧) :=
    (subsingleton_singleFunctor_shift_iff.{_, _, u, w} (of R R) (of R κ)).mpr
      (Ext.subsingleton_of_projective _ _) _ (by lia)
  have := (homShiftSourceEquiv k B P ((d : ℤ) - n) n d (by lia)).surjective.subsingleton
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩

end IsRegularLocalRing
