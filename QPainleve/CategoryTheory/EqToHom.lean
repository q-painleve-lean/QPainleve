/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.EqToHom

/-! # Transport of a composition constraint -/

public section

namespace CategoryTheory

/-- A square comparing a single functor to a composite remains commutative
after transporting its objects along equalities, including the middle object
in the intermediate category. -/
theorem NatTrans.eqToHom_comp_map_conjugate {C₀ C₁ C₂ : Type*} [Category* C₀] [Category* C₁]
    [Category* C₂] (F : C₀ ⥤ C₁) (G : C₁ ⥤ C₂) {K : C₀ ⥤ C₂}
    (δ : K ⟶ F ⋙ G) {U U' : C₀} {V V' : C₁} {X X' Y Y' : C₂}
    (i : U' = U) (j : V' = V) (l : X' = X) (m : Y' = Y)
    (a : X ⟶ Y) (b : X ⟶ K.obj U) (c : Y ⟶ G.obj V) (d : V ⟶ F.obj U)
    (h : b ≫ δ.app U = a ≫ c ≫ G.map d) :
    (eqToHom l ≫ b ≫ K.map (eqToHom i.symm)) ≫ δ.app U' =
      (eqToHom l ≫ a ≫ eqToHom m.symm) ≫
        (eqToHom m ≫ c ≫ G.map (eqToHom j.symm)) ≫
          G.map (eqToHom j ≫ d ≫ F.map (eqToHom i.symm)) := by
  subst U' V' X' Y'
  simp only [eqToHom_refl]
  rw [K.map_id, G.map_id, F.map_id, Category.comp_id, Category.comp_id, Category.comp_id]
  erw [Category.id_comp, Category.id_comp, Category.id_comp, Category.id_comp, Category.comp_id]
  exact h

/-- A functor preserves a transported morphism, composing the endpoint
equalities with those already present in the image. -/
theorem Functor.map_eqToHom_comp_of_eq {C B : Type*} [Category* C] [Category* B] (V : C ⥤ B)
    {x y x' y' : C} {a b : B} {u : x ⟶ y} {v : x' ⟶ y'} {g : a ⟶ b}
    {hx : x = x'} {hy : y' = y} {ha : V.obj x' = a} {hb : b = V.obj y'}
    (hu : u = eqToHom hx ≫ v ≫ eqToHom hy)
    (hv : V.map v = eqToHom ha ≫ g ≫ eqToHom hb) :
    V.map u = eqToHom ((congrArg V.obj hx).trans ha) ≫ g ≫
      eqToHom (hb.trans (congrArg V.obj hy)) := by
  subst x y a b
  simp [hu, hv]

/-- Both components of an isomorphism transported along endpoint equalities. -/
theorem Iso.hom_inv_of_eqToIso_trans {C : Type*} [Category* C] {x y x' y' : C}
    {e : x ≅ y} {d : x' ≅ y'} {hx : x = x'} {hy : y' = y}
    (he : e = eqToIso hx ≪≫ d ≪≫ eqToIso hy) :
    e.hom = eqToHom hx ≫ d.hom ≫ eqToHom hy ∧
    e.inv = eqToHom hy.symm ≫ d.inv ≫ eqToHom hx.symm := by
  subst e
  exact ⟨rfl, Category.assoc _ _ _⟩

/-- Transport a composite with a natural transformation along equalities at both ends. -/
theorem NatTrans.app_comp_eqToHom_of_eq {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (α : G ⟶ F) {x y : C} (p : x = y) {a b d : D}
    (q : a = d) (r : b = d) (f : F.obj x ⟶ b) (g : F.obj y ⟶ a)
    (hf : f = eqToHom (congrArg F.obj p) ≫ g ≫ eqToHom (q.trans r.symm)) :
    α.app x ≫ f ≫ eqToHom r =
      eqToHom (congrArg G.obj p) ≫ α.app y ≫ g ≫ eqToHom q := by
  subst y b a
  simp [hf]

end CategoryTheory
