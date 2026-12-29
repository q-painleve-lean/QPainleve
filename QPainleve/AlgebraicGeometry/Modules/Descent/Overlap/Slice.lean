/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Descent.Overlap
public import TauCeti.CategoryTheory.Sites.Descent.Over
public import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

/-! # Agreement on overlaps for descent morphisms over a base scheme -/

public noncomputable section

open CategoryTheory Bicategory Opposite TauCeti.AlgebraicGeometry.Descent
open CategoryTheory.Limits hiding pullback
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {B : Scheme.{u}} {J : Type*} {Y : Over B} {T : J → Over B}
    (f : ∀ i, T i ⟶ Y)
    {F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (τ : F ⟶ modulesPseudofunctor.over B)

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- Under a forgetful transformation to modules over the slice,
a morphism of canonical descent data agrees on scheme overlaps. -/
theorem mapsAgreeOnOverlaps_of_descentHom {M N : F.obj (O Y)}
    (a : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N) :
    MapsAgreeOnOverlaps (fun i ↦ (f i).left)
      (M := (τ.app (O Y)).toFunctor.obj M) (N := (τ.app (O Y)).toFunctor.obj N)
      (fun i ↦ τ.mapPullHom (a.hom i)) := by
  let e := τ.toDescentDataCompMapDescentDataIso f
  let v := Pseudofunctor.DescentData.toDescentDataCompOverFunctorIso modulesPseudofunctor f
  let b := v.inv.app ((τ.app (O Y)).toFunctor.obj M) ≫
    (Pseudofunctor.DescentData.overFunctor modulesPseudofunctor f).map
      (e.inv.app M ≫ (τ.mapDescentData f).map a ≫ e.hom.app N) ≫
    v.hom.app ((τ.app (O Y)).toFunctor.obj N)
  have hb (i : J) : b.hom i = τ.mapPullHom (a.hom i) := by
    dsimp only [b, v]
    rw [Pseudofunctor.DescentData.comp_hom, Pseudofunctor.DescentData.comp_hom]
    erw [Pseudofunctor.DescentData.toDescentDataCompOverFunctorIso_inv_app_hom,
      Pseudofunctor.DescentData.toDescentDataCompOverFunctorIso_hom_app_hom,
      Category.id_comp, Category.comp_id]
    dsimp only [e]
    erw [Pseudofunctor.DescentData.overFunctor_map_hom, Pseudofunctor.DescentData.comp_hom,
      Pseudofunctor.DescentData.comp_hom,
      Pseudofunctor.StrongTrans.toDescentDataCompMapDescentDataIso_inv_app_hom,
      Pseudofunctor.StrongTrans.toDescentDataCompMapDescentDataIso_hom_app_hom]
    exact (τ.mapPullHom_def _).symm
  intro i j
  have hc := b.comm _ (pullback.fst (f i).left (f j).left)
    (pullback.snd (f i).left (f j).left) rfl pullback.condition.symm
  erw [hb i, hb j, modulesPseudofunctor_toDescentData_obj_hom,
    modulesPseudofunctor_toDescentData_obj_hom] at hc
  exact hc

end AlgebraicGeometry.Scheme.Modules
