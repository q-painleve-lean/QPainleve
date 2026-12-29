/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! # Pullback of tensor products with a varying line -/

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory Functor.LaxMonoidal

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

local notation "P" => InvertibleSheaf.pullback

/-- Tensoring by compatible maps of lines commutes with the pullback composition isomorphism. -/
theorem μ_pullbackComp_inv_app {U T Z : Scheme.{u}} (g : T ⟶ U) (h : Z ⟶ T)
    (M A : InvertibleSheaf U) {B : InvertibleSheaf T} {C : InvertibleSheaf Z}
    (a : B ⟶ (P g).obj A) (b : C ⟶ (P h).obj B) (c : C ⟶ (P (h ≫ g)).obj A)
    (hc : c ≫ (InvertibleSheaf.pullbackComp h g).inv.app A = b ≫ (P h).map a) :
    ((P (h ≫ g)).obj M ◁ c ≫ μ (P (h ≫ g)) M A) ≫
        (InvertibleSheaf.pullbackComp h g).inv.app (M ⊗ A) =
      (InvertibleSheaf.pullbackComp h g).inv.app M ▷ C ≫
        ((P h).obj ((P g).obj M) ◁ b ≫ μ (P h) ((P g).obj M) B) ≫
          (P h).map ((P g).obj M ◁ a ≫ μ (P g) M A) := by
  rw [Category.assoc, NatTrans.IsMonoidal.tensor (τ := (InvertibleSheaf.pullbackComp h g).inv),
    tensorHom_def'_assoc, ← Category.assoc, ← whiskerLeft_comp, hc, whisker_exchange_assoc,
    comp_μ, Functor.map_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
    ← μ_natural_right_assoc]
  rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
