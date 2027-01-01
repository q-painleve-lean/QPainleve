/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Equivalence

/-!
# Comparing categories presented by a common source

For equivalences out of a common source, the transition from one target
to another is the composite of the first inverse with the second functor.
The comparison of two successive transitions with the direct transition
cancels the intervening equivalence. We allow arbitrary functors at
the outer ends. The two cancellations in a triple composite commute.
-/

public section

open CategoryTheory.Functor

namespace CategoryTheory.Equivalence

variable {W A B C D : Type*} [Category* W] [Category* A] [Category* B]
    [Category* C] [Category* D]

/-- Cancel an intermediate equivalence between two arbitrary functors.
For the inverse of an equivalence this uses the counit of that equivalence. -/
def cancelMiddleIso (e : W ≌ B) (F : A ⥤ W) (G : W ⥤ C) :
    (F ⋙ e.functor) ⋙ (e.inverse ⋙ G) ≅ F ⋙ G :=
  associator _ _ _ ≪≫ isoWhiskerLeft F (e.funInvIdAssoc G)

variable (e : W ≌ B) (F : A ⥤ W) (G : W ⥤ C)

@[simp] theorem cancelMiddleIso_hom_app (X : A) :
    (e.cancelMiddleIso F G).hom.app X = G.map (e.unitInv.app (F.obj X)) := by
  simp [cancelMiddleIso]

@[simp] theorem cancelMiddleIso_inv_app (X : A) :
    (e.cancelMiddleIso F G).inv.app X = G.map (e.unit.app (F.obj X)) := by
  simp [cancelMiddleIso]

/-- At the left endpoint cancellation is the counit, followed by the
last functor. -/
theorem cancelMiddleIso_inverse_left :
    e.cancelMiddleIso e.inverse G =
      isoWhiskerRight e.counitIso _ ≪≫ (e.inverse ⋙ G).leftUnitor := by
  ext X
  simp [unitInv_app_inverse]

/-- At the right endpoint cancellation is the counit whiskered by
the first functor. -/
theorem cancelMiddleIso_functor_right :
    e.cancelMiddleIso F e.functor =
      isoWhiskerLeft _ e.counitIso ≪≫ (F ⋙ e.functor).rightUnitor := by
  ext X
  simp [counit_app_functor]

/-- For four presentations of the same category, either order of
eliminating the two intermediate equivalences gives the same comparison. -/
theorem cancelMiddleIso_assoc (f : W ≌ C) (H : W ⥤ D) :
    isoWhiskerRight (e.cancelMiddleIso F f.functor) (f.inverse ⋙ H) ≪≫
      f.cancelMiddleIso F H =
    associator _ _ _ ≪≫
      isoWhiskerLeft (F ⋙ e.functor) (f.cancelMiddleIso e.inverse H) ≪≫
      e.cancelMiddleIso F H := by
  ext X
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerRight_hom, isoWhiskerLeft_hom,
    whiskerRight_app, whiskerLeft_app, cancelMiddleIso_hom_app, comp_obj,
    Functor.comp_map, associator_hom_app, Category.id_comp, ← H.map_comp]
  exact congrArg H.map (f.unitInv_naturality (e.unitInv.app (F.obj X)))

/-- Transport a presentation of `P` by `X` through the common source. -/
@[expose, simps! hom inv]
def inverseCompObjIso {X : W} {P : B} (i : e.functor.obj X ≅ P) :
    G.obj X ≅ (e.inverse ⋙ G).obj P :=
  (e.funInvIdAssoc G).symm.app X ≪≫ (e.inverse ⋙ G).mapIso i

/-- Transporting a chosen identification twice and cancelling gives
the same identification as direct transport. -/
theorem inverseCompObjIso_cancelMiddleIso (f : W ≌ C) (H : W ⥤ D)
    {X : W} {P : B} (i : e.functor.obj X ≅ P) :
    f.inverseCompObjIso H (e.inverseCompObjIso f.functor i) ≪≫
      (f.cancelMiddleIso e.inverse H).app P = e.inverseCompObjIso H i := by
  ext
  simp only [Iso.trans_hom, Iso.app_hom, inverseCompObjIso_hom, cancelMiddleIso_hom_app,
    ← f.functor.map_comp, ← H.map_comp, Category.assoc]
  rw [← Category.assoc, f.unit_naturality, Category.assoc]
  simp

end CategoryTheory.Equivalence
