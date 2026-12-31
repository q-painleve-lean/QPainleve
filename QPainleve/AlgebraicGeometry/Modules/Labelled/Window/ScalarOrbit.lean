/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Labelled.Window.Line
public import QPainleve.AlgebraicGeometry.LineBundle.ScalarOrbit.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Basic

/-! # Scalar action on the line of a labelled window -/

public section

open CategoryTheory CategoryTheory.Mod.Labelled
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.ObjectProperty

/-- Global units act with weight one on any selected window that is a line. -/
theorem hasWeightOne_windowLine {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] {I G J B : Type*}
    (P : ObjectProperty (Mod.Labelled I G A)) (σ : J → B → I × G) (t : J → B)
    (hw : ∀ M : P.FullSubcategory, TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y
      ((windowFunctor t).obj ((Mod.Labelled.select σ).obj M.obj))) :
    (P.windowLine σ t hw).HasWeightOne (labelledScalarAction P) := by
  rw [Functor.hasWeightOne_iff]
  intro M g
  let V := (Mod.Labelled.select σ).obj M.obj
  let f := (P.ι ⋙ Mod.Labelled.select σ).map (labelledScalars P M g).asIso.hom
  have hf : (windowIso t f).hom = globalSectionsSmul (window V t : Y.Modules) g := by
    apply (cancel_mono (window V t).arrow).mp
    erw [windowIso_hom_arrow, globalSectionsSmul_naturality]
    exact congrArg ((window V t).arrow ≫ ·) ((congrArg (·.hom.hom)
      (select_map_iso σ (labelledScalars P M g).asIso.hom.hom)).trans
        (labelledScalars_hom P M g))
  erw [labelledScalarAction_hom_app, windowLine_map, windowFunctor_map, hf,
    globalSectionsSmul_naturality, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    globalSectionsSmul_naturality, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

end CategoryTheory.ObjectProperty
