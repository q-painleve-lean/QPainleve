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
@[expose, simps! functor inverse_obj unitIso_hom_app unitIso_inv_app]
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

/-- The inverse lifts each conjugated map. -/
@[simp] theorem equivalenceOfObjIso_inverse_map {X Y : D} (f : X ⟶ Y) :
    (h.equivalenceOfObjIso e).inverse.map f = h.preimage ((e X).hom ≫ f ≫ (e Y).inv) := by
  let := h.faithful
  exact liftOfFaithful_map_eq (𝟭 D) F G e (lifts) (f := f) (h.map_preimage _)

@[simp] theorem equivalenceOfObjIso_counitIso_app (Y : D) :
    (h.equivalenceOfObjIso e).counitIso.app Y = e Y := by
  let := h.faithful
  apply Iso.ext
  exact liftOfFaithfulCompIso_hom_app (𝟭 D) F G e (lifts) Y

end CategoryTheory.Functor.FullyFaithful
