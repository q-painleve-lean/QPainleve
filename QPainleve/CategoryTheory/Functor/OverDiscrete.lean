/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.UncurryDiscrete
import TauCeti.CategoryTheory.Functor.Currying

/-! # Equivalences varying over a discrete parameter -/

public section

namespace CategoryTheory

variable {I C D : Type*} [Category* C] [Category* D]

namespace Functor

/-- Apply the specified functor on each fibre and keep the parameter. -/
def overDiscrete (F : I → C ⥤ D) : Discrete I × C ⥤ Discrete I × D :=
  (CategoryTheory.Prod.fst _ _).prod' (uncurry.obj (Discrete.functor F))

variable (F : I → C ⥤ D)

@[simp] theorem overDiscrete_obj (p : Discrete I × C) :
    (overDiscrete F).obj p = (p.1, (F p.1.as).obj p.2) := by rfl

@[simp] theorem overDiscrete_map {i : Discrete I} {X Y : C} (a : X ⟶ Y) :
    (overDiscrete F).map (X := (i, X)) (Y := (i, Y)) ⟨𝟙 _, a⟩ =
      eqToHom (overDiscrete_obj F (i, X)) ≫
        (𝟙 i, (F i.as).map a) ≫ eqToHom (overDiscrete_obj F (i, Y)).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp [overDiscrete, uncurry_obj_map]

/-- Assemble the comparison with the second projection after applying
a functor on each fibre. This only uses naturality within one fibre. -/
def isoOverDiscreteSnd (H : Discrete I × C ⥤ D)
    (e : ∀ i, CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H ≅ F i) :
    H ≅ overDiscrete F ⋙ CategoryTheory.Prod.snd _ _ :=
  isoByFiber fun i ↦ e i.as ≪≫
    (eqToIso (const_obj_prod'_comp_uncurry_obj (Discrete.functor F) i (𝟭 C))).symm

@[simp] theorem isoOverDiscreteSnd_hom_app (H : Discrete I × C ⥤ D)
    (e : ∀ i, CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H ≅ F i) (p : Discrete I × C) :
    (isoOverDiscreteSnd F H e).hom.app p =
      (e p.1.as).hom.app p.2 ≫ eqToHom (by simp) := by
  erw [isoOverDiscreteSnd, isoByFiber_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Iso.symm_hom, eqToIso.inv, CategoryTheory.eqToHom_app]

@[simp] theorem isoOverDiscreteSnd_inv_app (H : Discrete I × C ⥤ D)
    (e : ∀ i, CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H ≅ F i) (p : Discrete I × C) :
    (isoOverDiscreteSnd F H e).inv.app p =
      eqToHom (by simp) ≫ (e p.1.as).inv.app p.2 := by
  erw [isoOverDiscreteSnd, isoByFiber_inv_app, Iso.trans_inv, NatTrans.comp_app,
    Iso.symm_inv, eqToIso.hom, CategoryTheory.eqToHom_app]

variable {J C' D' : Type*} [Category* C'] [Category* D'] (G : J → C' ⥤ D')
    (φ : Discrete I ⥤ Discrete J) (A : C ⥤ C') (B : D ⥤ D')
    (e : ∀ i, F i ⋙ B ≅ A ⋙ G (φ.obj (Discrete.mk i)).as)

/-- Transport a family over a map of parameters, allowing functors on
both the input and the output categories. -/
def overDiscreteCompIso :
    overDiscrete F ⋙ φ.prod B ≅ φ.prod A ⋙ overDiscrete G :=
  isoByFiber fun i ↦ NatIso.ofComponents
    (fun X ↦ Iso.prod (Iso.refl (φ.obj i)) ((e i.as).app X)) (by
      intro X Y b
      ext
      · exact Subsingleton.elim _ _
      · simpa [overDiscrete, uncurry_obj_map] using! (e i.as).hom.naturality b)

@[simp] theorem overDiscreteCompIso_hom_app (p : Discrete I × C) :
    (overDiscreteCompIso F G φ A B e).hom.app p =
      eqToHom (by simp) ≫ CategoryTheory.Prod.mkHom (𝟙 (φ.obj p.1)) ((e p.1.as).hom.app p.2) ≫
        eqToHom (by simp) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [overDiscreteCompIso, isoByFiber_hom_app]
  rfl

@[simp] theorem overDiscreteCompIso_inv_app (p : Discrete I × C) :
    (overDiscreteCompIso F G φ A B e).inv.app p =
      eqToHom (by simp) ≫ CategoryTheory.Prod.mkHom (𝟙 (φ.obj p.1)) ((e p.1.as).inv.app p.2) ≫
        eqToHom (by simp) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rw [overDiscreteCompIso, isoByFiber_inv_app]
  rfl

end Functor

namespace Equivalence

variable (E : I → (C ≌ D))

/-- Assemble equivalences along a discrete parameter. The inverse uses
the specified fibrewise inverses, with no global choice of a preimage. -/
def overDiscrete : Discrete I × C ≌ Discrete I × D := by
  refine Equivalence.mk' (Functor.overDiscrete fun i ↦ (E i).functor)
    (Functor.overDiscrete fun i ↦ (E i).inverse) ?_ ?_ ?_
  · exact Functor.isoByFiber fun i ↦ NatIso.ofComponents
      (fun X ↦ Iso.prod (Iso.refl i) ((E i.as).unitIso.app X)) (by
        intro X Y b
        ext
        · exact Subsingleton.elim _ _
        · simp [Functor.overDiscrete, Functor.uncurry_obj_map])
  · exact Functor.isoByFiber fun i ↦ NatIso.ofComponents
      (fun X ↦ Iso.prod (Iso.refl i) ((E i.as).counitIso.app X)) (by
        intro X Y b
        ext
        · exact Subsingleton.elim _ _
        · simp [Functor.overDiscrete, Functor.uncurry_obj_map])
  · intro p
    ext
    · exact Subsingleton.elim _ _
    · simp [Functor.overDiscrete, Functor.uncurry_obj_map]

@[simp] theorem overDiscrete_functor :
    (overDiscrete E).functor = Functor.overDiscrete (fun i ↦ (E i).functor) := by rfl

@[simp] theorem overDiscrete_inverse :
    (overDiscrete E).inverse = Functor.overDiscrete (fun i ↦ (E i).inverse) := by rfl

@[simp] theorem overDiscrete_unitIso_hom_app (p : Discrete I × C) :
    (overDiscrete E).unitIso.hom.app p =
      CategoryTheory.Prod.mkHom (𝟙 p.1)
        ((E p.1.as).unitIso.hom.app p.2) ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  unfold overDiscrete
  rw [Functor.isoByFiber_hom_app]
  rfl

@[simp] theorem overDiscrete_unitIso_inv_app (p : Discrete I × C) :
    (overDiscrete E).unitIso.inv.app p =
      eqToHom (by simp) ≫ CategoryTheory.Prod.mkHom (𝟙 p.1)
        ((E p.1.as).unitIso.inv.app p.2) := by
  erw [eqToHom_refl, Category.id_comp]
  unfold overDiscrete
  rw [Functor.isoByFiber_inv_app]
  rfl

@[simp] theorem overDiscrete_counitIso_hom_app (p : Discrete I × D) :
    (overDiscrete E).counitIso.hom.app p =
      eqToHom (by simp) ≫ CategoryTheory.Prod.mkHom (𝟙 p.1)
        ((E p.1.as).counitIso.hom.app p.2) := by
  erw [eqToHom_refl, Category.id_comp]
  unfold overDiscrete
  rw [Functor.isoByFiber_hom_app]
  rfl

@[simp] theorem overDiscrete_counitIso_inv_app (p : Discrete I × D) :
    (overDiscrete E).counitIso.inv.app p =
      CategoryTheory.Prod.mkHom (𝟙 p.1)
        ((E p.1.as).counitIso.inv.app p.2) ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  unfold overDiscrete
  rw [Functor.isoByFiber_inv_app]
  rfl

end Equivalence

end CategoryTheory
