/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Window.Functor
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Scalar.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Endomorphisms

/-! # Scalar automorphisms and the character on a rank-one window -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

variable {Y : Scheme.{u}} {I G : Type*} {A : Y.Modules} [MonObj A]
    {P : ObjectProperty (Mod.Labelled I G A)} (V : P.FullSubcategory) (t : I → G)

local notation "s" => labelledScalars P V

/-- Scalar automorphisms have weight one on every window, without an
Euler characteristic condition. -/
@[simp] theorem windowIso_hom_scalar (u : Γ(Y, ⊤)ˣ) :
    (Mod.Labelled.windowIso t (s u).asIso.hom.hom).hom =
      (window V t : Y.Modules).globalSectionsSmul u := by
  apply (cancel_mono (window V t).arrow).mp
  exact (Mod.Labelled.windowIso_hom_arrow t (s u).asIso.hom.hom).trans
    ((congrArg ((window V t).arrow ≫ ·) (labelledScalars_hom _ _ u)).trans
      (globalSectionsSmul_naturality _ _).symm)

variable (hV : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window V t))

/-- The character by which automorphisms act on a line window. -/
def windowCharacter : Aut V →* Γ(Y, ⊤)ˣ :=
  letI := hV
  (unitsGlobalSectionsMulEquivAut (window V t : Y.Modules)).symm.toMonoidHom.comp
    ((Iso.conjAut (eqToIso (windowFunctor_obj t V))).toMonoidHom.comp ((windowFunctor t).mapAut V))

theorem windowCharacter_spec (a : Aut V) :
    (window V t : Y.Modules).globalSectionsSmul (windowCharacter V t hV a) =
      (Mod.Labelled.windowIso t a.asIso.hom.hom).hom := by
  let _ := hV
  simp [windowCharacter, Iso.conjAut]

/-- The scalar subgroup is split by any invertible window. -/
@[simp] theorem windowCharacter_scalar (u : Γ(Y, ⊤)ˣ) :
    windowCharacter V t hV (s u) = u := by
  let _ := hV
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  rw [windowCharacter_spec, windowIso_hom_scalar]

include hV in
/-- Each scalar orbit of isomorphisms contains a unique representative
inducing a prescribed identification of the window lines. -/
theorem existsUnique_scalar_normalization {W : P.FullSubcategory} (a : W ⟶ V)
    (b : (window W t : Y.Modules) ≅ (window V t : Y.Modules)) :
    ∃! u : Γ(Y, ⊤)ˣ, (Mod.Labelled.windowIso t (a.hom ≫ (s u).asIso.hom.hom)).hom = b.hom := by
  let _ := hV
  simp only [Mod.Labelled.windowIso_comp, windowIso_hom_scalar]
  exact existsUnique_comp_globalSectionsSmul_eq _ (Mod.Labelled.windowIso t a.hom) b

include hV in
/-- Scalar automorphisms are detected by the line window. -/
theorem injective_labelledScalars : Function.Injective s :=
  Function.LeftInverse.injective (windowCharacter_scalar V t hV)

include hV in
/-- Intertwined automorphisms have the same character on a line window. -/
theorem windowCharacter_eq_of_intertwines {W : P.FullSubcategory}
    (hW : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y (window W t))
    (a : V ⟶ W) (x : Aut V) (y : Aut W) (h : x.asIso.hom ≫ a = a ≫ y.asIso.hom) :
    windowCharacter V t hV x = windowCharacter W t hW y := by
  let _ := hV
  apply Units.ext
  apply globalSectionsSmul_injective (window V t : Y.Modules)
  apply (cancel_mono (Mod.Labelled.windowIso t a.hom).hom).mp
  rw [windowCharacter_spec, globalSectionsSmul_naturality, windowCharacter_spec]
  have ha : x.asIso.hom.hom ≫ a.hom = a.hom ≫ y.asIso.hom.hom := congrArg (·.hom) h
  rw [← Mod.Labelled.windowIso_comp, ha, Mod.Labelled.windowIso_comp]

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
