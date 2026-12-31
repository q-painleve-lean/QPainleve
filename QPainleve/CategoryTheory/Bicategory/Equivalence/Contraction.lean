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

/-- Contract the middle pair of arrows using a specified counit. -/
@[simps! -isSimp] def contractIso (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (g : w ⟶ c) :
    (f ≫ r) ≫ l ≫ g ≅ f ≫ g :=
  α_ _ _ _ ≪≫ whiskerLeftIso f
    ((α_ _ _ _).symm ≪≫ whiskerRightIso ε g ≪≫ λ_ g)

/-- On four presentations of one object, the two middle cancellations commute. -/
theorem contractIso_assoc {s : w ⟶ c} {k : c ⟶ w}
    (f : a ⟶ w) (ε : r ≫ l ≅ 𝟙 w) (δ : s ≫ k ≅ 𝟙 w) (g : w ⟶ d) :
    (contractIso f ε s).hom ▷ (k ≫ g) ≫ (contractIso f δ g).hom =
      (α_ (f ≫ r) (l ≫ s) (k ≫ g)).hom ≫ (f ≫ r) ◁ (contractIso l δ g).hom ≫
        (contractIso f ε g).hom := by
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (ε.hom ▷ (s ≫ k) ≫ 𝟙 w ◁ δ.hom) ▷ g ⊗≫ 𝟙 _ := by
      dsimp [contractIso, whiskerLeftIso, whiskerRightIso]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      dsimp [contractIso, whiskerLeftIso, whiskerRightIso]
      bicategory

namespace Equivalence

/-- Inserting the source unit before contraction gives the left unitor. -/
theorem unit_contractIso (e : b ≌ w) (g : w ⟶ c) :
    e.unit.hom ▷ (e.hom ≫ g) ≫ (contractIso e.hom e.counit g).hom = (λ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ (leftZigzag e.unit.hom e.counit.hom) ▷ g ⊗≫ 𝟙 _ := by
      dsimp [contractIso, whiskerLeftIso, whiskerRightIso, leftZigzag]
      bicategory
    _ = _ := by rw [e.left_triangle_hom]; bicategory

/-- Inserting the target unit before contraction gives the right unitor. -/
theorem whisker_unit_contractIso (f : a ⟶ w) (e : b ≌ w) :
    (f ≫ e.inv) ◁ e.unit.hom ≫ (contractIso f e.counit e.inv).hom = (ρ_ _).hom := by
  calc
    _ = 𝟙 _ ⊗≫ f ◁ (rightZigzag e.unit.hom e.counit.hom) ⊗≫ 𝟙 _ := by
      dsimp [contractIso, whiskerLeftIso, whiskerRightIso, rightZigzag]
      bicategory
    _ = _ := by rw [e.right_triangle_hom]; bicategory

end Equivalence

end CategoryTheory.Bicategory
