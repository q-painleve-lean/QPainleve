/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Basic
public import QPainleve.Algebra.Category.ModuleCat.Ext.RegularLocalRing.ResidueField
import QPainleve.CategoryTheory.Linear.Shift
public import QPainleve.RingTheory.LocalRing.ResidueDual
import QPainleve.LinearAlgebra.Pairing.Simple
import TauCeti.Algebra.Homology.DerivedCategory.Ext.Stalk
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import TauCeti.Algebra.Homology.DerivedCategory.Linear
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Generator

/-! # The trace pairing on the shifted regular module -/

public section

open CategoryTheory CategoryTheory.Abelian IsLocalRing ModuleCat DerivedCategory
open CategoryTheory.Linear
open scoped ModuleCat.Algebra

universe u w

namespace IsRegularLocalRing

variable {R : Type u} [CommRing R] [IsRegularLocalRing R]
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] {d : ℕ}

local notation "κ" => ResidueField R
local notation "F" => singleFunctor (ModuleCat R) (0 : ℤ)
local notation "P" => (Functor.obj F (of R κ))
local notation "B" => (Functor.obj F (of R R))

variable (hd : ringKrullDim R = d)
include hd

/-- Any nonzero class with values in the local ring admits a
postcomposition on which the given functional does not vanish. -/
private theorem compPairing_regularModule_shift_flip_injective
    {k : Type*} [CommRing k] [Algebra k R]
    {E : Type*} [AddCommGroup E] [Module k E]
    {τ : (P ⟶ (P)⟦(d : ℤ)⟧) →ₗ[k] E} (hτ : τ ≠ 0) :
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
  simpa only [LinearMap.flip_apply, compPairing_apply, LinearMap.zero_apply,
    TauCeti.homSingleSelfEquiv_symm_apply_of] using
    LinearMap.congr_fun hg (((TauCeti.homSingleSelfEquiv k R (of R κ) 0).symm x)⟦(d : ℤ)⟧')

omit hd in
private noncomputable def regularModuleShiftHomEquiv (k : Type*) [CommRing k] [Algebra k R]
    (d : ℕ) : ((B)⟦(d : ℤ)⟧ ⟶ (P)⟦(d : ℤ)⟧) ≃ₗ[k] κ := by
  -- Evaluation uses restriction along the algebra map on the bundled module.
  -- Compare that action with the native scalar action on the residue field.
  let b₁ : (B ⟶ P) ≃ₗ[k] κ := by
    let e₀ := TauCeti.homSingleSelfEquiv k R (of R κ) 0
    let a₀ : (B ⟶ P) ≃+ κ := by
      let : Module k (of R κ) := ModuleCat.Algebra.instModuleCarrier
      exact e₀.toAddEquiv
    refine { toAddEquiv := a₀, map_smul' := fun c f ↦ ?_ }
    have hc (x : κ) := IsScalarTower.algebraMap_smul R c x
    let : Module k (of R κ) := ModuleCat.Algebra.instModuleCarrier
    exact (LinearEquiv.map_smul e₀ c f).trans (hc (e₀ f))
  exact ((shiftFunctor _ (d : ℤ)).homLinearEquiv k B P).symm.trans b₁

variable {k : Type*} [Field k] [Algebra k R]

/-- Finiteness of the residue extension upgrades the generator pairing
to duality over the base field. -/
private theorem compPairing_regularModule_shift_bijective [Module.Finite k κ]
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) :
    Function.Bijective (compPairing τ ((B)⟦(d : ℤ)⟧)) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField k hd
  let a : (P ⟶ (B)⟦(d : ℤ)⟧) ≃ₗ[k] κ := Ext.homLinearEquiv.symm.trans e
  let b := regularModuleShiftHomEquiv (R := R) k d
  have := Module.Finite.equiv a.symm
  have := Module.Finite.equiv b.symm
  apply LinearMap.flip_bijective_iff₁.mp
  have h := compPairing_regularModule_shift_flip_injective hd hτ
  refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp h⟩
  rw [Subspace.dual_finrank_eq, a.finrank_eq, b.finrank_eq]

private theorem hasTraceDuality_regularModule_of_bijective
    {l E : Type*} [CommRing l] [Algebra l R] [AddCommGroup E] [Module l E]
    {τ : (P ⟶ (P)⟦(d : ℤ)⟧) →ₗ[l] E}
    (h : Function.Bijective (compPairing τ ((B)⟦(d : ℤ)⟧))) :
    hasTraceDuality τ B := by
  rw [hasTraceDuality_iff]
  intro n
  by_cases hn : n = (d : ℤ)
  · subst n
    exact h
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
  have := (homShiftSourceEquiv l B P ((d : ℤ) - n) n d (by lia)).surjective.subsingleton
  exact Function.bijective_of_subsingleton' _

/-- The trace pairing on the regular module is perfect in all degrees.
Away from degree `d` both sides vanish. -/
theorem hasTraceDuality_regularModule [Module.Finite k κ]
    {τ : Module.Dual k (P ⟶ (P)⟦(d : ℤ)⟧)} (hτ : τ ≠ 0) :
    hasTraceDuality τ B := by
  exact hasTraceDuality_regularModule_of_bijective hd
    (compPairing_regularModule_shift_bijective hd hτ)

/-- Over the local ring itself, take the trace with values in its residue field. -/
theorem hasTraceDuality_regularModule_residueField
    {τ : (P ⟶ (P)⟦(d : ℤ)⟧) →ₗ[R] κ} (hτ : τ ≠ 0) :
    hasTraceDuality τ B := by
  obtain ⟨e⟩ := nonempty_linearEquiv_ext_residueField R hd
  let a : (P ⟶ (B)⟦(d : ℤ)⟧) ≃ₗ[R] κ := Ext.homLinearEquiv.symm.trans e
  have hs := isSimpleModule_residueField R
  have := a.isSimpleModule_iff.mpr hs
  have := (regularModuleShiftHomEquiv (R := R) R d).isSimpleModule_iff.mpr hs
  exact hasTraceDuality_regularModule_of_bijective hd
    (LinearMap.bijective_of_injective_flip_of_isSimpleModule
      (compPairing_regularModule_shift_flip_injective hd hτ))

end IsRegularLocalRing
