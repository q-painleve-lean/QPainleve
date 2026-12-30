/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Adjunction.Unique

/-! # Units of adjunctions under restriction -/

public section

namespace CategoryTheory.Adjunction

variable {C D E H : Type*} [Category* C] [Category* D] [Category* E] [Category* H]
    {L : C ⥤ D} {R : D ⥤ C} {F : E ⥤ H} {G : H ⥤ E}
    {U : C ⥤ E} {W : E ⥤ C} {V : D ⥤ H} {Z : H ⥤ D}

/-- The unit can be tested after restriction along a pair of reflective localizations.
The two squares need only commute up to isomorphism. No compatibility between the
chosen isomorphisms is needed, since we only test invertibility. -/
theorem isIso_map_unit_app_iff_of_comp
    (a : L ⊣ R) (b : F ⊣ G) (u : U ⊣ W) (v : V ⊣ Z)
    [W.Full] [W.Faithful] [Z.Full] [Z.Faithful]
    (e : L ⋙ V ≅ U ⋙ F) (e' : R ⋙ U ≅ V ⋙ G) (X : C) :
    IsIso (U.map (a.unit.app X)) ↔ IsIso (b.unit.app (U.obj X)) := by
  have hv : IsIso (V.map (v.unit.app (L.obj X))) := by
    erw [← isIso_comp_right_iff _ (v.counit.app _), v.left_triangle_components]
    infer_instance
  have h : IsIso (U.map (R.map (v.unit.app (L.obj X)))) := by
    change IsIso ((R ⋙ U).map (v.unit.app (L.obj X)))
    erw [← isIso_comp_right_iff _ (e'.hom.app _), e'.hom.naturality, Functor.comp_map]
    infer_instance
  have hu : IsIso (U.map (u.unit.app X)) := by
    erw [← isIso_comp_right_iff _ (u.counit.app _), u.left_triangle_components]
    infer_instance
  let c := (a.comp v).ofNatIsoLeft e
  have hi := c.unit_rightAdjointUniq_hom_app (u.comp b) X
  erw [← isIso_comp_right_iff _ (U.map (R.map (v.unit.app (L.obj X)))),
    ← U.map_comp, ← a.comp_unit_app v X,
    ← isIso_comp_right_iff _ (U.map ((Z ⋙ R).map (e.hom.app X))), ← U.map_comp]
  change IsIso (U.map (c.unit.app X)) ↔ _
  rw [← isIso_comp_right_iff _
    (U.map ((c.rightAdjointUniq (u.comp b)).hom.app ((U ⋙ F).obj X))), ← U.map_comp, hi,
    comp_unit_app, U.map_comp, isIso_comp_left_iff]
  rw [← isIso_comp_right_iff _ (u.counit.app _)]
  change IsIso ((W ⋙ U).map (b.unit.app (U.obj X)) ≫ u.counit.app _) ↔ _
  rw [u.counit.naturality, isIso_comp_left_iff, Functor.id_map]

end CategoryTheory.Adjunction
