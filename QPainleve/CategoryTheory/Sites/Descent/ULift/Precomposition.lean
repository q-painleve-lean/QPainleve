/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.ULift
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Descent after reindexing a universe lift -/

public section

namespace CategoryTheory.Pseudofunctor

open Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

universe w z

variable {B : Type*} [Category* B] (G : LocallyDiscrete B ⥤ᵖ Cat)

/-- The flexible unit comparison acts on the underlying morphisms
by the original unit comparison. -/
@[simp] theorem ulift_mapId'_hom_toNatTrans_app {X : LocallyDiscrete B}
    (f : X ⟶ X) (h : f = 𝟙 X) (x : G.ulift.{w, z}.obj X) :
    (G.ulift.{w, z}.mapId' f h).hom.toNatTrans.app x =
      (ulift.equivalence.{w, z} G X).functor.map ((G.mapId' f h).hom.toNatTrans.app
        ((ulift.equivalence.{w, z} G X).inverse.obj x)) := by
  subst f
  rw [mapId'_eq_mapId, mapId'_eq_mapId, ulift_mapId_hom_toNatTrans_app]

variable {C D : Type*} [Category* C] [Category* D] (H : LocallyDiscrete D ⥤ᵖ Cat)
    (P : LocallyDiscrete C ⥤ᵖ LocallyDiscrete D)

/-- Universe lift commutes with reindexing. All components are identities. -/
-- Expose the identity functors so the transition components have equal endpoints.
@[expose] def uliftComp :
    (P.comp H).ulift.{w, z} ⟶ P.comp H.ulift.{w, z} :=
  .ofComponents (fun _ ↦ 𝟭 _) (fun _ ↦ Iso.refl _)
    (fun X x ↦ by
      erw [Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.id_map,
        ulift_mapId_hom_toNatTrans_app, comp_mapId_eq_mapId', comp_mapId_eq_mapId',
        ulift_mapId'_hom_toNatTrans_app]
      rfl)
    (fun f g x ↦ by
      erw [Iso.refl_hom, NatTrans.id_app, Category.id_comp, Functor.id_map,
        Iso.refl_hom, NatTrans.id_app, Category.id_comp, Iso.refl_hom, NatTrans.id_app,
        Functor.map_id, Category.comp_id]
      have h := (P.comp H).ulift_mapComp'_hom_toNatTrans_app.{w, z}
        f g (f ≫ g) rfl x
      rw [mapComp'_eq_mapComp, mapComp'_eq_mapComp] at h
      erw [h, comp_mapComp_eq_mapComp', comp_mapComp_eq_mapComp',
        ulift_mapComp'_hom_toNatTrans_app]
      rfl)

@[simp] theorem uliftComp_app (X : LocallyDiscrete C) :
    ((uliftComp.{w, z} H P).app X).toFunctor = 𝟭 _ := by rfl

@[simp] theorem uliftComp_naturality_hom_app {X Y : LocallyDiscrete C} (f : X ⟶ Y)
    (x : (P.comp H).ulift.{w, z}.obj X) :
    ((uliftComp.{w, z} H P).naturality f).hom.toNatTrans.app x = 𝟙 _ := by rfl

@[simp] theorem uliftComp_naturality_inv_app {X Y : LocallyDiscrete C} (f : X ⟶ Y)
    (x : (P.comp H).ulift.{w, z}.obj X) :
    ((uliftComp.{w, z} H P).naturality f).inv.toNatTrans.app x = 𝟙 _ := by rfl

variable (K : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat) (T : C ⥤ D)

/-- Precomposition of a universe lift is a stack precisely when the
precomposition of the original family is. -/
theorem isStack_comp_ulift_iff {J : GrothendieckTopology C} :
    (T.op.toPseudofunctor.comp K.ulift.{w, z}).IsStack J ↔
      (T.op.toPseudofunctor.comp K).IsStack J := by
  rw [← isStack_iff_of_isEquivalence (uliftComp.{w, z} K T.op.toPseudofunctor)
    (fun U ↦ inferInstanceAs (𝟭 ((T.op.toPseudofunctor.comp K).ulift.{w, z}.obj
      ⟨op U⟩)).IsEquivalence)]
  exact isStack_ulift_iff _

end CategoryTheory.Pseudofunctor
