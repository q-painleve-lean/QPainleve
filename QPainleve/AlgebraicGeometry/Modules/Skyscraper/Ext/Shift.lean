/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Dimension
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Vanishing
import QPainleve.Algebra.Homology.DerivedCategory.Ext.Vanishing

/-! # Derived endomorphisms of a point in low degrees -/

public noncomputable section

open CategoryTheory CategoryTheory.Abelian

universe u w

namespace AlgebraicGeometry.Scheme.Modules

open DerivedCategory

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (p : X)

local notation "A" => (X.presheaf.stalk p)
local notation "κ" => (IsLocalRing.ResidueField A)
local notation "P" => (skyscraperResidueField p)

local notation "F" => (singleFunctor X.Modules (0 : ℤ))
local notation "D" => (Functor.obj F P)

section Linear

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))]

/-- Endomorphisms of the degree-zero point object are scalars in its residue field. -/
def skyscraperResidueFieldHomShiftZeroEquiv : (D ⟶ (D)⟦(0 : ℤ)⟧) ≃ₗ[k] κ :=
  (Ext.homLinearEquiv (n := 0)).symm.trans (skyscraperResidueFieldExtZeroEquiv p k)

/-- Morphisms to the first shift of a point are dual to the local cotangent space. -/
def skyscraperResidueFieldHomShiftOneEquiv :
    (D ⟶ (D)⟦(1 : ℤ)⟧) ≃ₗ[k] Module.Dual κ (IsLocalRing.CotangentSpace A) :=
  (Ext.homLinearEquiv (n := 1)).symm.trans (skyscraperResidueFieldExtOneEquiv p k)

@[simp] theorem skyscraperResidueFieldHomShiftZeroEquiv_hom (a : Ext.{u} P P 0) :
    skyscraperResidueFieldHomShiftZeroEquiv p k a.hom =
      skyscraperResidueFieldExtZeroEquiv p k a :=
  congrArg (skyscraperResidueFieldExtZeroEquiv p k)
    ((Ext.homLinearEquiv.{w, u} (R := k)).symm_apply_apply a)

@[simp] theorem skyscraperResidueFieldHomShiftOneEquiv_hom (a : Ext.{u} P P 1) :
    skyscraperResidueFieldHomShiftOneEquiv p k a.hom =
      skyscraperResidueFieldExtOneEquiv p k a :=
  congrArg (skyscraperResidueFieldExtOneEquiv p k)
    ((Ext.homLinearEquiv.{w, u} (R := k)).symm_apply_apply a)

end Linear

/-- At a regular point only shifts between zero and the local dimension can contribute. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_outside
    [IsRegularLocalRing A] {i : ℤ} (hi : i < 0 ∨ ringKrullDim A < i.toNat) :
    Subsingleton (D ⟶ (D)⟦i⟧) := by
  refine (subsingleton_hom_singleFunctor_shift_iff.{_, _, u, w} _ _ i).mpr ?_
  rintro n rfl
  exact subsingleton_selfExt_skyscraperResidueField_of_ringKrullDim_lt p
    (by simpa using hi.resolve_left (by lia))

omit [HasDerivedCategory X.Modules] in
/-- Products of two first self-extensions at a regular point of dimension at most one vanish. -/
theorem ext_one_comp_ext_one_skyscraperResidueField_eq_zero
    [IsRegularLocalRing A] (hd : ringKrullDim A < 2)
    (a b : Ext.{u} P P 1) : a.comp b (show 1 + 1 = 2 from rfl) = 0 := by
  have := subsingleton_selfExt_skyscraperResidueField_of_ringKrullDim_lt p
    (n := 2) (by simpa using hd)
  exact Subsingleton.elim _ _

end AlgebraicGeometry.Scheme.Modules
