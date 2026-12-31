/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.ModuliFunctor

/-! # Restriction of the presheaf of isomorphism classes -/

public section

open CategoryTheory Bicategory

universe v w

namespace CategoryTheory.Pseudofunctor

variable {C D : Type*} [Category* C] [Category* D] (P : D ⥤ C)
    (F : LocallyDiscrete C ⥤ᵖ Cat.{v, w})

local notation "H" => Pseudofunctor.comp (Functor.toPseudofunctor P) F

/-- Forming isomorphism classes commutes with restriction of the base. -/
def moduliFunctorCompIso : (H).moduliFunctor ≅ P ⋙ F.moduliFunctor := by
  refine NatIso.ofComponents (fun U ↦
    { hom := TypeCat.ofHom ((H).moduliLift (U := U) (fun x ↦ F.moduliClass (U := P.obj U) x)
        fun x y h ↦ F.moduliClass_eq_iff.mpr h)
      inv := TypeCat.ofHom (F.moduliLift (U := P.obj U) (fun x ↦ (H).moduliClass (U := U) x)
        fun x y h ↦ (H).moduliClass_eq_iff.mpr h)
      hom_inv_id := ?_
      inv_hom_id := ?_ }) ?_
  · ext x
    obtain ⟨x, rfl⟩ := (H).moduliClass_surjective U x
    simp only [Functor.comp_obj, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, moduliLift_moduliClass, id_apply]
    exact moduliLift_moduliClass _ _ _ _
  · ext x
    obtain ⟨x, rfl⟩ := F.moduliClass_surjective (P.obj U) x
    simp only [Functor.comp_obj, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      TypeCat.Fun.coe_mk, moduliLift_moduliClass, id_apply]
    exact moduliLift_moduliClass _ _ _ _
  · intro U V f
    ext x
    obtain ⟨x, rfl⟩ := (H).moduliClass_surjective U x
    simp only [Functor.comp_obj, TypeCat.Fun.toFun_apply, comp_apply, TypeCat.hom_ofHom,
      moduliFunctor_map_moduliClass, TypeCat.Fun.coe_mk, moduliLift_moduliClass, Functor.comp_map]
    exact (F.moduliFunctor_map_moduliClass (P.map f) x).symm

-- Apply these rules before `Functor.comp_obj` rewrites the types of the components.
@[simp↓]
theorem moduliFunctorCompIso_hom_app_moduliClass {U : D} (x : F.obj (.mk (P.obj U))) :
    (moduliFunctorCompIso P F).hom.app U ((H).moduliClass x) = F.moduliClass x :=
  moduliLift_moduliClass _ _ _ _

@[simp↓]
theorem moduliFunctorCompIso_inv_app_moduliClass {U : D} (x : F.obj (.mk (P.obj U))) :
    (moduliFunctorCompIso P F).inv.app U (F.moduliClass x) = (H).moduliClass (U := U) x :=
  moduliLift_moduliClass _ _ _ _

end CategoryTheory.Pseudofunctor
