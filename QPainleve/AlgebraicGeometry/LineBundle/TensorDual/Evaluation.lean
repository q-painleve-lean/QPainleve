/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! # Evaluation after identifying a line bundle with a module -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable {X : Scheme.{u}}

/-- After identifying the line with a module and its dual with the internal Hom
to the unit, line bundle evaluation agrees with internal Hom evaluation. -/
theorem evaluationDualIso_hom_eq_ihom_ev_of_eq (L : InvertibleSheaf X) (J : X.Modules)
    (e : L.obj = J) (d : L.dual.obj = (ihom J).obj (𝟙_ X.Modules)) :
    L.dual.obj ◁ eqToHom e.symm ≫ (β_ _ _).hom ≫ L.evaluationDualIso.hom =
      eqToHom d ▷ J ≫ (β_ _ _).hom ≫ (ihom.ev J).app (𝟙_ X.Modules) := by
  subst J
  rw [InvertibleSheaf.evaluationDualIso_hom, InvertibleSheaf.evaluationDualIsoSheaf_hom,
    eqToIso.hom, eqToHom_refl, whiskerLeft_id, Category.id_comp,
    BraidedCategory.braiding_naturality_left_assoc, whiskerLeft_eqToHom]
  rfl

end TauCeti.AlgebraicGeometry.InvertibleSheaf
