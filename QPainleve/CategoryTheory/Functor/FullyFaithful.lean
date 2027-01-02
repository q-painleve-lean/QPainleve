/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Functor.LiftFaithful

/-!
# Equivalence with prescribed object lifts

Given a fully faithful functor and a chosen lift of every object together
with an identification, construct the inverse using those lifts. In particular
the counit is the given family of identifications.
-/

public noncomputable section

open CategoryTheory

namespace CategoryTheory.Functor.FullyFaithful

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}
    (h : F.FullyFaithful) (G : D → C) (e : ∀ Y, F.obj (G Y) ≅ Y)

local notation "lifts" => fun ⦃_ _⦄ _ ↦ Exists.intro (h.preimage _) (h.map_preimage _)

variable {G}

/-- The given isomorphisms serve as the counit, with unit obtained by
lifting the inverse isomorphisms along the fully faithful functor. -/
def equivalenceOfObjIso : C ≌ D := by
  let := h.faithful
  exact {
    functor := F
    inverse := liftOfFaithful (𝟭 D) F G e (lifts)
    unitIso := NatIso.ofComponents (fun X ↦ h.preimageIso (e (F.obj X)).symm)
      (fun f ↦ h.map_injective (by
        simp only [preimageIso, id_obj, comp_obj, id_map, map_comp, comp_map,
          map_liftOfFaithful_map, Iso.symm_hom]
        erw [h.map_preimage, h.map_preimage, Iso.inv_hom_id_assoc]
        rfl))
    counitIso := liftOfFaithfulCompIso (𝟭 D) F G e (lifts)
    functor_unitIso_comp := fun X ↦ by
      simp only [preimageIso, id_obj, comp_obj, NatIso.ofComponents_hom_app,
        liftOfFaithfulCompIso_hom_app, Iso.symm_hom]
      erw [h.map_preimage, Iso.inv_hom_id] }

@[simp] theorem equivalenceOfObjIso_functor : (h.equivalenceOfObjIso e).functor = F := (rfl)

@[simp] theorem equivalenceOfObjIso_inverse_obj (Y : D) :
    (h.equivalenceOfObjIso e).inverse.obj Y = G Y := (rfl)

local notation "ℰ" => h.equivalenceOfObjIso e

/-- The inverse lifts each conjugated map between the prescribed objects. -/
@[simp] theorem equivalenceOfObjIso_inverse_map {X Y : D} (f : X ⟶ Y) :
    (ℰ).inverse.map f = eqToHom (h.equivalenceOfObjIso_inverse_obj e X) ≫
      h.preimage ((e X).hom ≫ f ≫ (e Y).inv) ≫
      eqToHom (h.equivalenceOfObjIso_inverse_obj e Y).symm := by
  let := h.faithful
  refine (conj_eqToHom_iff_heq _ _ (h.equivalenceOfObjIso_inverse_obj e X)
    (h.equivalenceOfObjIso_inverse_obj e Y)).mpr ?_
  exact heq_of_eq (liftOfFaithful_map_eq (𝟭 D) F G e (lifts) (f := f) (h.map_preimage _))

/-- The counit is the given family of identifications. -/
@[simp] theorem equivalenceOfObjIso_counitIso_app (Y : D) :
    (ℰ).counitIso.app Y = eqToIso (show (ℰ).functor.obj ((ℰ).inverse.obj Y) = F.obj (G Y)
      by simp) ≪≫ e Y := by
  let := h.faithful
  apply Iso.ext
  unfold equivalenceOfObjIso
  erw [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact liftOfFaithfulCompIso_hom_app (𝟭 D) F G e (lifts) Y

/-- The unit lifts the inverse of the identification at the image of the object. -/
@[simp] theorem equivalenceOfObjIso_unitIso_app (X : C) :
    (ℰ).unitIso.app X = h.preimageIso (e (F.obj X)).symm ≪≫
      eqToIso (show G (F.obj X) = (ℰ).inverse.obj ((ℰ).functor.obj X) by simp) := by
  unfold equivalenceOfObjIso
  erw [eqToIso_refl, Iso.trans_refl]
  rfl

end CategoryTheory.Functor.FullyFaithful
