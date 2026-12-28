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

open FilteredModule ModuleCat.ExtendScalars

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
@[simp↓] theorem extendId_hom_app_oneTmul (x : X.carrier) :
    ((e A).hom.app X).equiv (oneTmul (RingHom.id A.obj) X.carrier x) = x := by
  erw [extendId_hom_app_equiv_apply, oneTmul_apply]
  simp

/-- Associativity of the comparison over three successive ring maps. -/
theorem extend_assoc (fg : A ⟶ C) (gh : B ⟶ D) (fgh : A ⟶ D)
    (hfg : f ≫ g = fg) (hgh : g ≫ h = gh) (hfgh : fg ≫ h = fgh) :
    (c fg h fgh hfgh).hom.app X ≫ (F h).map ((c f g fg hfg).hom.app X) =
    (c f gh fgh (Category.comp_eq_of_comp_eq hfg hgh hfgh)).hom.app X ≫
      (c g h gh hgh).hom.app ((F f).obj X) := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, comp_equiv_apply, extendComp_hom_app_oneTmul,
    map_oneTmul h.hom.hom (ModuleCat.ofHom ((c f g fg hfg).hom.app X).equiv.toLinearMap),
    extendComp_hom_app_oneTmul,
    extendComp_hom_app_oneTmul, extendComp_hom_app_oneTmul]
  rfl

/-- Extending first along an identity gives the left unit law. -/
theorem extend_id_comp :
    (c (𝟙 A) f f (Category.id_comp f)).hom.app X ≫ (F f).map ((e A).hom.app X) = 𝟙 _ := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, extendComp_hom_app_oneTmul,
    map_oneTmul f.hom.hom (ModuleCat.ofHom ((e A).hom.app X).equiv.toLinearMap),
    extendId_hom_app_oneTmul, id_equiv_apply]
  rfl

/-- Extending last along an identity gives the right unit law. -/
theorem extend_comp_id :
    (c f (𝟙 B) f (Category.comp_id f)).hom.app X ≫ (e B).hom.app ((F f).obj X) = 𝟙 _ := by
  apply extend_hom_ext
  intro x
  erw [comp_equiv_apply, extendComp_hom_app_oneTmul, extendId_hom_app_oneTmul,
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

/-- The affine diagram is computed by the locally discrete pseudofunctor constructor. -/
@[simp] theorem pseudofunctor_def :
    pseudofunctor.{w, u} o hN v d =
      LocallyDiscrete.mkCatPseudofunctor (obj := fun A ↦ Cat.of (fibre.{w, u} o hN v d A))
        (fun f ↦ F f) (fun A ↦ e A) (fun f g k hk ↦ c f g k hk)
        (fun f g h fg gh fgh hfg hgh hfgh X ↦
          extend_assoc o hN v d f g h X fg gh fgh hfg hgh hfgh)
        (fun f X ↦ extend_id_comp o hN v d f X)
        (fun f X ↦ extend_comp_id o hN v d f X) := by rfl

instance (U : LocallyDiscrete (affineParameters.{w} ι).Elements) :
    IsGroupoid ((pseudofunctor.{w, u} o hN v d).obj U) :=
  inferInstanceAs (IsGroupoid (fibre.{w, u} o hN v d U.as))

end QPainleve.ToricQConnection.affineParameters
