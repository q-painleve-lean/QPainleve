/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Groupoid

/-! # Evaluation of a filtered module at one window -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration.Filtered

variable {Y : Scheme.{u}} {I D : Type*} [Fintype I] {A : Y.Modules} [MonObj A]
    {L : D → Y.Modules} {j : ∀ m, L m ⟶ A} {w : D → I → ℤ}
    {q : Γ(Y, ⊤)ˣ} {c : I → (𝟙_ Y.Modules ⟶ A)} {d : I → ℤ} {e : ℤ}

local notation "F" => Filtered j w q c d e

variable {V W : Filtered j w q c d e} (t : I → ℤ)

/-- An isomorphism of filtered modules restricts to the intersection even at
Euler characteristic zero. -/
def windowIso (a : V ⟶ W) : (window V t : Y.Modules) ≅ (window W t : Y.Modules) :=
  Subobject.mapIsoToOrderIsoObjIso ((Mod.forget A).mapIso a.hom.iso) (window V t) ≪≫
    Subobject.isoOfEq _ _ (map_window a t)

@[reassoc (attr := simp)]
theorem windowIso_hom_arrow (a : V ⟶ W) :
    (windowIso t a).hom ≫ (window W t).arrow = (window V t).arrow ≫ a.hom.iso.hom.hom := by
  erw [windowIso, Iso.trans_hom, Category.assoc, Subobject.isoOfEq, Subobject.ofLE_arrow,
    Subobject.mapIsoToOrderIsoObjIso_hom_arrow]
  rfl

theorem windowIso_comp {Z : F} (a : V ⟶ W) (b : W ⟶ Z) :
    (windowIso t (a ≫ b)).hom = (windowIso t a).hom ≫ (windowIso t b).hom := by
  apply (cancel_mono (window Z t).arrow).mp
  rw [windowIso_hom_arrow, Category.assoc, windowIso_hom_arrow, windowIso_hom_arrow_assoc]
  rfl

/-- The window as a functor on the filtered groupoid. -/
def windowFunctor : F ⥤ Y.Modules where
  obj V := window V t
  map a := (windowIso t a).hom
  map_id V := by
    apply (cancel_mono (window V t).arrow).mp
    rw [windowIso_hom_arrow, Category.id_comp]
    exact Category.comp_id _
  map_comp a b := windowIso_comp t a b

@[simp] theorem windowFunctor_obj (X : F) :
    (windowFunctor t).obj X = (window X t : Y.Modules) := by rfl

@[simp] theorem windowFunctor_map (a : V ⟶ W) :
    (windowFunctor t).map a = eqToHom (windowFunctor_obj t V) ≫
      (windowIso t a).hom ≫ eqToHom (windowFunctor_obj t W).symm := by
  simp [windowFunctor]
  rfl

/-- The natural inclusion in the underlying sheaf of modules. -/
def windowInclusion : windowFunctor t ⟶ (underlying : F ⥤ Y.Modules) where
  app X := eqToHom (windowFunctor_obj t X) ≫ (window X t).arrow
  naturality V W a := by
    simp only [windowFunctor]
    exact windowIso_hom_arrow t a

@[simp] theorem windowInclusion_app (X : F) :
    (windowInclusion t).app X = eqToHom (windowFunctor_obj t X) ≫ (window X t).arrow := by rfl

end AlgebraicGeometry.Scheme.Modules.Filtration.Filtered
