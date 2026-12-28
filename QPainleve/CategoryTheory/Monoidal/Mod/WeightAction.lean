/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
import TauCeti.CategoryTheory.EpiMono

/-! # Invertible homogeneous actions on modules over a monoid object -/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.ModObj

variable {C : Type*} [Category* C] [MonoidalCategory C]
    {A L K : C} [MonObj A] (X : C) [ModObj A X]

local notation "act" => ModObj.smul (M := A) (X := X)

/-- The product of two families of scalars acts by successive application. -/
@[reassoc] theorem tensorHom_mul_smul (j : L ⟶ A) (k : K ⟶ A) :
    (((j ⊗ₘ k) ≫ MonObj.mul (X := A)) ▷ X) ≫ act =
      (α_ L K X).hom ≫ L ◁ (k ▷ X ≫ act) ≫ j ▷ X ≫ act := by
  rw [comp_whiskerRight, Category.assoc, mul_smul_self, ← tensorHom_id,
    associator_naturality_assoc, tensorHom_id, tensorHom_def', Category.assoc,
    whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc]

/-- An invertible pairing into the unit gives an invertible composite
of the two corresponding actions, in the indicated order. -/
theorem isIso_whiskerLeft_smul_comp {j : L ⟶ A} {k : K ⟶ A} (e : L ⊗ K ≅ 𝟙_ C)
    (h : (j ⊗ₘ k) ≫ MonObj.mul (X := A) = e.hom ≫ MonObj.one (X := A)) :
    IsIso (L ◁ (k ▷ X ≫ act) ≫ j ▷ X ≫ act) := by
  rw [← isIso_comp_left_iff (α_ L K X).hom, ← tensorHom_mul_smul, h,
    comp_whiskerRight, Category.assoc, one_smul_self]
  infer_instance

/-- If two families multiply to the unit via isomorphisms in both
orders, each acts by an isomorphism on any module. No braiding or
choice of a generator of either family is required. -/
theorem isIso_whiskerRight_smul {j : L ⟶ A} {k : K ⟶ A} (e : L ⊗ K ≅ 𝟙_ C)
    (e' : K ⊗ L ≅ 𝟙_ C)
    (h : (j ⊗ₘ k) ≫ MonObj.mul (X := A) = e.hom ≫ MonObj.one (X := A))
    (h' : (k ⊗ₘ j) ≫ MonObj.mul (X := A) = e'.hom ≫ MonObj.one (X := A)) :
    IsIso (j ▷ X ≫ act) := by
  have he := isIso_whiskerLeft_smul_comp X e h
  have he' := isIso_whiskerLeft_smul_comp X e' h'
  have ht : IsIso (L ◁ (K ◁ (j ▷ X ≫ act) ≫ k ▷ X ≫ act)) := inferInstance
  rw [whiskerLeft_comp] at ht
  have := IsIso.of_isIso_comp_of_isIso_comp ht he
  exact IsIso.of_isIso_comp_left (L ◁ (k ▷ X ≫ act)) _

end CategoryTheory.ModObj
