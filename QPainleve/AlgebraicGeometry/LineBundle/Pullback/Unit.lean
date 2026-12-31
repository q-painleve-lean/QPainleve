/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality

/-! # Unit comparisons for pullbacks of invertible sheaves -/

public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

local notation "P" => InvertibleSheaf.pullback

/-- The pulled-back unit comparison cancels the identity comparison after transport. -/
theorem ε_pullback_comp_pullbackId_hom_app {S : Scheme.{u}} {f : S ⟶ S} (h : f = 𝟙 S) :
    ε (P f) ≫ eqToHom (congrArg (fun g ↦ (P g).obj (𝟙_ _)) h) ≫
      (InvertibleSheaf.pullbackId S).hom.app (𝟙_ _) = 𝟙 _ := by
  subst f
  rw [eqToHom_refl, Category.id_comp, NatTrans.IsMonoidal.unit]
  rfl

/-- Pullback along a composite acts on the unit by the two successive comparisons. -/
theorem ε_pullback_comp_pullbackCompIsoOfEq_inv_app {S T U : Scheme.{u}}
    {f : S ⟶ T} {g : T ⟶ U} {h : S ⟶ U}
    (w : f ≫ g = h) :
    ε (P h) ≫ (InvertibleSheaf.pullbackCompIsoOfEq w).inv.app (𝟙_ _) =
      ε (P f) ≫ (P f).map (ε (P g)) := by
  subst h
  rw [InvertibleSheaf.pullbackCompIsoOfEq_inv_app, eqToHom_refl, Category.id_comp,
    NatTrans.IsMonoidal.unit, comp_ε]

end TauCeti.AlgebraicGeometry.InvertibleSheaf
