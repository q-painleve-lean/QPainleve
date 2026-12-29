/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Ext.Product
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

@[simp] theorem skyscraperResidueFieldHomShiftZeroEquiv_comp
    (a b : D ⟶ (D)⟦(0 : ℤ)⟧) :
    skyscraperResidueFieldHomShiftZeroEquiv p k (ShiftedHom.comp a b (zero_add (0 : ℤ))) =
      skyscraperResidueFieldHomShiftZeroEquiv p k a *
        skyscraperResidueFieldHomShiftZeroEquiv p k b := by
  exact (congrArg (skyscraperResidueFieldExtZeroEquiv p k)
    (Ext.homEquiv_symm_comp (X := P) (Y := P) (Z := P) (i := 0) (j := 0) a b (zero_add 0))).trans
      (skyscraperResidueFieldExtZeroEquiv_comp p k _ _)

@[simp] theorem skyscraperResidueFieldHomShiftOneEquiv_comp_of_first_deg_zero
    (a : D ⟶ (D)⟦(0 : ℤ)⟧) (b : D ⟶ (D)⟦(1 : ℤ)⟧) :
    skyscraperResidueFieldHomShiftOneEquiv p k (ShiftedHom.comp a b (zero_add (1 : ℤ))) =
      skyscraperResidueFieldHomShiftZeroEquiv p k a •
        skyscraperResidueFieldHomShiftOneEquiv p k b := by
  exact (congrArg (skyscraperResidueFieldExtOneEquiv p k)
    (Ext.homEquiv_symm_comp (X := P) (Y := P) (Z := P) (i := 0) (j := 1) a b (zero_add 1))).trans
      (skyscraperResidueFieldExtOneEquiv_comp_of_first_deg_zero p k _ _)

@[simp] theorem skyscraperResidueFieldHomShiftOneEquiv_comp_of_second_deg_zero
    (b : D ⟶ (D)⟦(1 : ℤ)⟧) (a : D ⟶ (D)⟦(0 : ℤ)⟧) :
    skyscraperResidueFieldHomShiftOneEquiv p k (ShiftedHom.comp b a (add_zero (1 : ℤ))) =
      skyscraperResidueFieldHomShiftZeroEquiv p k a •
        skyscraperResidueFieldHomShiftOneEquiv p k b := by
  exact (congrArg (skyscraperResidueFieldExtOneEquiv p k)
    (Ext.homEquiv_symm_comp (X := P) (Y := P) (Z := P) (i := 1) (j := 0) b a (add_zero 1))).trans
      (skyscraperResidueFieldExtOneEquiv_comp_of_second_deg_zero p k _ _)

end Linear

/-- At a regular point only shifts between zero and the local dimension can contribute. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_outside
    [IsRegularLocalRing A] {i : ℤ} (hi : i < 0 ∨ ringKrullDim A < i.toNat) :
    Subsingleton (D ⟶ (D)⟦i⟧) := by
  refine (subsingleton_hom_singleFunctor_shift_iff.{_, _, u, w} _ _ i).mpr ?_
  rintro n rfl
  exact subsingleton_selfExt_skyscraperResidueField_of_ringKrullDim_lt p
    (by simpa using hi.resolve_left (by lia))

end AlgebraicGeometry.Scheme.Modules
