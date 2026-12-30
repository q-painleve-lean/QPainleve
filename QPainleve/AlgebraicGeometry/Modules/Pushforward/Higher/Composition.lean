/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Presheaf
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.Unit
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Vanishing of higher direct images after an acyclic direct image -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

private noncomputable def higherDirectImageToSheafIso (M : X.Modules) (n : ℕ) :
    (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((f.higherDirectImage n).obj M) ≅
      (presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{u}).obj
        ((Opens.map f.base).op ⋙
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M).cohomologyPresheaf n) := by
  let J := Opens.grothendieckTopology Y
  let a := presheafToSheaf J AddCommGrpCat.{u}
  let H := (SheafOfModules.toSheaf Y.ringCatSheaf).obj ((f.higherDirectImage n).obj M)
  let φ := (PresheafOfModules.toPresheaf Y.ringCatSheaf.obj).map
    ((f.higherDirectImagePresheafToSheaf n).app M)
  have : IsIso (a.map φ) := (J.W_iff _).mp (f.higherDirectImagePresheafToSheaf_mem_W n M)
  exact (asIso ((sheafificationAdjunction J AddCommGrpCat.{u}).counit.app H)).symm ≪≫
    (asIso (a.map φ)).symm ≪≫ a.mapIso (f.higherDirectImagePresheafToPresheafIso M n)

private noncomputable def higherDirectImageCompToSheafIso (g : Y ⟶ Z) (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    (SheafOfModules.toSheaf Z.ringCatSheaf).obj
        ((g.higherDirectImage n).obj ((pushforward f).obj M)) ≅
      (SheafOfModules.toSheaf Z.ringCatSheaf).obj (((f ≫ g).higherDirectImage n).obj M) :=
  g.higherDirectImageToSheafIso _ _ ≪≫
    (presheafToSheaf _ _).mapIso (Functor.isoWhiskerLeft (Opens.map g.base).op
      (f.cohomologyPresheafPushforwardIsoOfIsZeroHigherDirectImage M hM n)) ≪≫
    ((f ≫ g).higherDirectImageToSheafIso M n).symm

/-- After an acyclic first direct image, vanishing in any degree can be tested after
pushing the sheaf forward along the first morphism. -/
theorem isZero_higherDirectImage_comp_iff (g : Y ⟶ Z) (M : X.Modules)
    (hM : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj M)) (n : ℕ) :
    IsZero (((f ≫ g).higherDirectImage n).obj M) ↔
      IsZero ((g.higherDirectImage n).obj ((pushforward f).obj M)) := by
  let U := SheafOfModules.toSheaf Z.ringCatSheaf
  refine (U.isZero_obj_iff _).symm.trans (Iff.trans ?_ (U.isZero_obj_iff _))
  exact (f.higherDirectImageCompToSheafIso g M hM n).symm.isZero_iff

/-- If the first morphism recovers the structure sheaf, a second morphism has the
same higher direct image vanishing for the structure sheaf as the composite. -/
theorem isZero_higherDirectImage_comp_unit_iff (g : Y ⟶ Z)
    (hf : ∀ U, IsIso (f.app U))
    (h : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules))) (n : ℕ) :
    IsZero (((f ≫ g).higherDirectImage n).obj (𝟙_ X.Modules)) ↔
      IsZero ((g.higherDirectImage n).obj (𝟙_ Y.Modules)) := by
  rw [f.isZero_higherDirectImage_comp_iff g _ h]
  let e : (𝟙_ Y.Modules) ≅ (pushforward f).obj (𝟙_ X.Modules) :=
    @asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom)
      (f.isIso_unitToPushforwardObjUnit_of_isIso_app hf)
  exact ((g.higherDirectImage n).mapIso e).symm.isZero_iff

end AlgebraicGeometry.Scheme.Hom
