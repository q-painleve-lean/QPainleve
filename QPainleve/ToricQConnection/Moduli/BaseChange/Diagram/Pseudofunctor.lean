/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Moduli.BaseChange.Diagram.Parameters
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # The pseudofunctor of affine filtered modules -/

public noncomputable section

open CategoryTheory Module
open scoped CategoryTheory.Bicategory

universe w u

namespace QPainleve.ToricQConnection.affineParameters

open FilteredModule

variable {ι : Type*} {A B C D : (affineParameters.{w} ι).Elements}
    {N : Type*} [AddCommGroup N] [Free ℤ N] [Fintype ι]
    (o : Orientation ℤ N (Fin 2)) (hN : finrank ℤ N = 2)
    (v : ι → N) (d : ι → ℤ)

local notation "F" => extend o hN v d
local notation "e" => extendId o hN v d
local notation "c" => extendComp o hN v d

variable (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D)
    (X : fibre.{w, u} o hN v d A)

/-- The tensor unit constraint removes the inserted unit. -/
theorem extendId_hom_app_includeVector (x : X.carrier) :
    ((e A).hom.app X).equiv (includeVector o hN v d (𝟙 A) X x) = x := by
  simp

/-- Associativity of the comparison over three successive ring maps. -/
theorem extend_assoc (fg : A ⟶ C) (gh : B ⟶ D) (fgh : A ⟶ D)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) :
    (c fg h fgh hfgh).hom.app X ≫ (F h).map ((c f g fg hfg).hom.app X) =
    (c f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app X ≫
      (c g h gh hgh).hom.app ((F f).obj X) := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, comp_equiv_apply, extendComp_hom_app_includeVector,
    extend_map_includeVector, extendComp_hom_app_includeVector,
    extendComp_hom_app_includeVector, extendComp_hom_app_includeVector]
  rfl

/-- Extending first along an identity gives the left unit law. -/
theorem extend_id_comp :
    (c (𝟙 A) f f (Category.id_comp f)).hom.app X ≫ (F f).map ((e A).hom.app X) = 𝟙 _ := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, extendComp_hom_app_includeVector, extend_map_includeVector,
    extendId_hom_app_includeVector, id_equiv_apply]
  rfl

/-- Extending last along an identity gives the right unit law. -/
theorem extend_comp_id :
    (c f (𝟙 B) f (Category.comp_id f)).hom.app X ≫ (e B).hom.app ((F f).obj X) = 𝟙 _ := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, extendComp_hom_app_includeVector, extendId_hom_app_includeVector,
    id_equiv_apply]

/-- The groupoids of affine filtered modules, covariant in the ring with
its period and labelled centre coordinates. -/
@[expose] def pseudofunctor : LocallyDiscrete (affineParameters.{w} ι).Elements ⥤ᵖ Cat :=
  LocallyDiscrete.mkCatPseudofunctor (obj := fun A ↦ Cat.of (fibre.{w, u} o hN v d A))
    (fun f ↦ F f) (fun A ↦ e A) (fun f g k hk ↦ c f g k hk)
    (fun f g h fg gh fgh hfg hgh hfgh X ↦
      extend_assoc o hN v d f g h X fg gh fgh hfg hgh hfgh)
    (fun f X ↦ extend_id_comp o hN v d f X)
    (fun f X ↦ extend_comp_id o hN v d f X)

instance (U : LocallyDiscrete (affineParameters.{w} ι).Elements) :
    IsGroupoid ((pseudofunctor.{w, u} o hN v d).obj U) :=
  inferInstanceAs (IsGroupoid (fibre.{w, u} o hN v d U.as))

variable {U V W : LocallyDiscrete (affineParameters.{w} ι).Elements}

@[simp] theorem pseudofunctor_obj (U : LocallyDiscrete (affineParameters.{w} ι).Elements) :
    (pseudofunctor.{w, u} o hN v d).obj U = Cat.of (fibre.{w, u} o hN v d U.as) := (rfl)

@[simp] theorem pseudofunctor_map_toFunctor (a : U ⟶ V) :
    ((pseudofunctor.{w, u} o hN v d).map a).toFunctor = F a.as := (rfl)

@[simp] theorem pseudofunctor_mapId_hom_app (Y : fibre.{w, u} o hN v d U.as) :
    ((pseudofunctor.{w, u} o hN v d).mapId U).hom.toNatTrans.app Y =
      (e U.as).hom.app Y := (rfl)

@[simp] theorem pseudofunctor_mapId_inv_app (Y : fibre.{w, u} o hN v d U.as) :
    ((pseudofunctor.{w, u} o hN v d).mapId U).inv.toNatTrans.app Y =
      (e U.as).inv.app Y := (rfl)

@[simp] theorem pseudofunctor_mapComp_hom_app (a : U ⟶ V) (b : V ⟶ W)
    (Y : fibre.{w, u} o hN v d U.as) :
    ((pseudofunctor.{w, u} o hN v d).mapComp a b).hom.toNatTrans.app Y =
      (c a.as b.as _ rfl).hom.app Y := (rfl)

@[simp] theorem pseudofunctor_mapComp_inv_app (a : U ⟶ V) (b : V ⟶ W)
    (Y : fibre.{w, u} o hN v d U.as) :
    ((pseudofunctor.{w, u} o hN v d).mapComp a b).inv.toNatTrans.app Y =
      (c a.as b.as _ rfl).inv.app Y := (rfl)

end QPainleve.ToricQConnection.affineParameters
