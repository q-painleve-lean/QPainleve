/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.RightEquiv

/-! # Lifting an isomorphism through a change of right factor -/

public section

namespace CategoryTheory.Limits.CategoricalPullback

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    (F : A ⥤ B) {G' : C ⥤ B} {G : D ⥤ B} (K : C ⥤ D) (e : G' ≅ K ⋙ G)

/-- An isomorphism between images lifts through the right-leg comparison
whenever its second component lifts through the given functor. -/
theorem exists_iso_mapRight_map_eq {x y : CategoricalPullback F G'}
    (b : (mapRight F K e).obj x ≅ (mapRight F K e).obj y)
    (i : x.snd ≅ y.snd)
    (hi : K.map i.hom = (eqToHom (mapRight_obj F K e x).symm ≫ b.hom ≫
      eqToHom (mapRight_obj F K e y)).snd) :
    ∃ p : x ≅ y, (mapRight F K e).map p.hom = b.hom := by
  let c := (eqToIso (mapRight_obj F K e x)).symm ≪≫ b ≪≫ eqToIso (mapRight_obj F K e y)
  let a := (π₁ F G).mapIso c
  have hn : G'.map i.hom ≫ e.hom.app y.snd = e.hom.app x.snd ≫ G.map (K.map i.hom) :=
    e.hom.naturality i.hom
  have hw : F.map a.hom ≫ (y.iso.hom ≫ e.hom.app y.snd) =
      (x.iso.hom ≫ e.hom.app x.snd) ≫ G.map c.hom.snd := c.hom.w
  change K.map i.hom = c.hom.snd at hi
  refine ⟨mkIso a i ?_, ?_⟩
  · rw [← cancel_mono (e.hom.app y.snd), Category.assoc, Category.assoc, hn, hi]
    exact hw.trans (Category.assoc _ _ _)
  · rw [← cancel_mono (eqToHom (mapRight_obj F K e y)),
      ← cancel_epi (eqToHom (mapRight_obj F K e x).symm)]
    exact hom_ext (mapRight_map_fst F K e _) ((mapRight_map_snd F K e _).trans hi)

end CategoryTheory.Limits.CategoricalPullback
