/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

/-! # Constructing strong transformations from inverse comparisons -/

public noncomputable section

open CategoryTheory CategoryTheory.Bicategory
open scoped Pseudofunctor.StrongTrans

universe v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {B : Type*} [Category* B] {F G : LocallyDiscrete B ⥤ᵖ Cat.{v, u}}
    (φ : ∀ i, F.obj i ⥤ G.obj i)
    (e : ∀ {i j} (a : i ⟶ j), φ i ⋙ (G.map a).toFunctor ≅ (F.map a).toFunctor ⋙ φ j)
    (hid : ∀ i M, (e (𝟙 i)).hom.app M ≫ (φ i).map ((F.mapId i).hom.toNatTrans.app M) =
      (G.mapId i).hom.toNatTrans.app ((φ i).obj M))
    (hcomp : ∀ {i j k} (a : i ⟶ j) (b : j ⟶ k) M,
      (e (a ≫ b)).hom.app M ≫ (φ k).map ((F.mapComp a b).hom.toNatTrans.app M) =
        (G.mapComp a b).hom.toNatTrans.app ((φ i).obj M) ≫
          (G.map b).toFunctor.map ((e a).hom.app M) ≫
            (e b).hom.app ((F.map a).toFunctor.obj M))

/-- The component constructor with constraints given in the direction
of base change, from pullback of the image to image of the pullback. -/
-- The component functors occur in the types of the naturality equations below.
@[expose] def ofInverseComponents : F ⟶ G :=
  ofComponents φ (fun a ↦ (e a).symm)
    (fun i M ↦ by
      exact (Iso.inv_comp_eq ((e (𝟙 i)).app M)).mpr (hid i M).symm)
    (fun {i j k} a b M ↦ by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.symm_hom, ← cancel_epi ((e (a ≫ b)).hom.app M),
        Iso.hom_inv_id_app_assoc, ← Category.assoc, hcomp]
      simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp,
        Iso.hom_inv_id_app]
      erw [Functor.map_id, Category.comp_id])

@[simp] theorem ofInverseComponents_app_toFunctor (i) :
    ((ofInverseComponents φ e hid hcomp).app i).toFunctor = φ i := by rfl

@[simp] theorem ofInverseComponents_naturality_hom_app {i j} (a : i ⟶ j) (M : F.obj i) :
    ((ofInverseComponents φ e hid hcomp).naturality a).hom.toNatTrans.app M =
      (e a).inv.app M := by rfl

@[simp] theorem ofInverseComponents_naturality_inv_app {i j} (a : i ⟶ j) (M : F.obj i) :
    ((ofInverseComponents φ e hid hcomp).naturality a).inv.toNatTrans.app M =
      (e a).hom.app M := by rfl

end CategoryTheory.Pseudofunctor.StrongTrans
