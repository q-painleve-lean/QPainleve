/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-! # Contracting two consecutive comparisons through a common object -/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type*} [Bicategory B] {a b c d w : B}
    {r : w ⟶ b} {l : b ⟶ w}

/-- Contract a composable pair in the middle using any 2-cell to the identity. -/
def contract (f : a ⟶ w) (ε : r ≫ l ⟶ 𝟙 w) (g : w ⟶ c) :
    (f ≫ r) ≫ l ≫ g ⟶ f ≫ g :=
  (α_ _ _ _).hom ≫ f ◁ ((α_ _ _ _).inv ≫ ε ▷ g ≫ (λ_ g).hom)

/-- Expand contraction into the associators, whiskered cell and left unitor. -/
theorem contract_def (f : a ⟶ w) (ε : r ≫ l ⟶ 𝟙 w) (g : w ⟶ c) :
    contract f ε g = (α_ _ _ _).hom ≫ f ◁ ((α_ _ _ _).inv ≫ ε ▷ g ≫ (λ_ g).hom) := (rfl)

/-- On four presentations of one object, the two middle cancellations commute. -/
theorem contract_assoc {s : w ⟶ c} {k : c ⟶ w}
    (f : a ⟶ w) (ε : r ≫ l ⟶ 𝟙 w) (δ : s ≫ k ⟶ 𝟙 w) (g : w ⟶ d) :
    contract f ε s ▷ (k ≫ g) ≫ contract f δ g =
      (α_ (f ≫ r) (l ≫ s) (k ≫ g)).hom ≫ (f ≫ r) ◁ contract l δ g ≫
        contract f ε g := by
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (ε ▷ (s ≫ k) ≫ 𝟙 w ◁ δ) ▷ g ⊗≫ 𝟙 _ := by
      dsimp [contract]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      dsimp [contract]
      bicategory

namespace Adjunction

/-- Inserting the source unit before contraction gives the left unitor. -/
theorem unit_contract (adj : l ⊣ r) (g : w ⟶ c) :
    adj.unit ▷ (l ≫ g) ≫ contract l adj.counit g = (λ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (leftZigzag adj.unit adj.counit) ▷ g ⊗≫ 𝟙 _ := by
      dsimp [contract, leftZigzag]
      bicategory
    _ = _ := by rw [adj.left_triangle]; bicategory

/-- Inserting the target unit before contraction gives the right unitor. -/
theorem whisker_unit_contract (f : a ⟶ w) (adj : l ⊣ r) :
    (f ≫ r) ◁ adj.unit ≫ contract f adj.counit r = (ρ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (rightZigzag adj.unit adj.counit) ⊗≫ 𝟙 _ := by
      dsimp [contract, rightZigzag]
      bicategory
    _ = _ := by rw [adj.right_triangle]; bicategory

end Adjunction

/-- Contract the middle pair of arrows using a specified counit. -/
@[simps! -isSimp] def contractIso (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (g : w ⟶ c) :
    (f ≫ r) ≫ l ≫ g ≅ f ≫ g :=
  α_ _ _ _ ≪≫ whiskerLeftIso f
    ((α_ _ _ _).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g)

/-- The forward map of an invertible contraction is the contraction of the forward cell. -/
@[simp] theorem contractIso_hom_eq_contract (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (g : w ⟶ c) :
    (contractIso f ε g).hom = contract f ε.hom g := (rfl)

/-- The inverse comparison cancels a contraction by an invertible cell. -/
@[reassoc (attr := simp)] theorem contractIso_inv_contract
    (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (g : w ⟶ c) :
    (contractIso f ε g).inv ≫ contract f ε.hom g = 𝟙 _ :=
  (contractIso f ε g).inv_hom_id

/-- A contraction by an invertible cell cancels the inverse comparison. -/
@[reassoc (attr := simp)] theorem contract_contractIso_inv
    (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (g : w ⟶ c) :
    contract f ε.hom g ≫ (contractIso f ε g).inv = 𝟙 _ :=
  (contractIso f ε g).hom_inv_id

/-- On four presentations of one object, the two middle cancellations commute. -/
theorem contractIso_assoc {s : w ⟶ c} {k : c ⟶ w}
    (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (δ : s ≫ k ≅ 𝟙 w) (g : w ⟶ d) :
    (contractIso f ε s).hom ▷ (k ≫ g) ≫ (contractIso f δ g).hom =
      (α_ (f ≫ r) (l ≫ s) (k ≫ g)).hom ≫ (f ≫ r) ◁ (contractIso l δ g).hom ≫
        (contractIso f ε g).hom :=
  contract_assoc f ε.hom δ.hom g

namespace Equivalence

/-- Inserting the source unit before contraction gives the left unitor. -/
theorem unit_contractIso (e : b ≌ w) (g : w ⟶ c) :
    e.unit.hom ▷ (e.hom ≫ g) ≫ (contractIso e.hom e.counit g).hom = (λ_ _).hom :=
  e.adj.unit_contract g

/-- Inserting the target unit before contraction gives the right unitor. -/
theorem whisker_unit_contractIso (f : a ⟶ w) (e : b ≌ w) :
    (f ≫ e.inv) ◁ e.unit.hom ≫ (contractIso f e.counit e.inv).hom = (ρ_ _).hom :=
  Adjunction.whisker_unit_contract f e.adj

end Equivalence

end CategoryTheory.Bicategory
