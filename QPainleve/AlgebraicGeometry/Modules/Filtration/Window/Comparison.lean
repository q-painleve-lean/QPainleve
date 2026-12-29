/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Window.Property

/-! # Evaluating an intersection along the arrows of a diagram -/

public noncomputable section

open CategoryTheory.Mod.Labelled.Restricted
open CategoryTheory Bicategory Opposite AlgebraicGeometry
open CategoryTheory.Limits (imageSubobject_mono)
open AlgebraicGeometry.Scheme.Modules
open scoped CategoryTheory.Obj Pseudofunctor.StrongTrans

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {C : Type*} [Category* C] {S : C ⥤ Scheme.{u}}
    {A : Pseudofunctor.MonoidFamily (overDiagram S)} {I G : Type*}
    (P : (A.labelled I G).ObjectProperty) [P.IsClosedUnderMapObj]
    (t : I → G) {X Y Z : C}

local notation "O" X:arg => LocallyDiscrete.mk (op X)

/-- The fibre presented using modules over the corresponding scheme. -/
abbrev labelledPropertyAt (X : C) :
    ObjectProperty (Mod.Labelled I G (algebraAt A X).X) := P.prop (O X)

local notation "F" X:arg => ObjectProperty.FullSubcategory (labelledPropertyAt P X)

/-- The given reindexing between these fibres. -/
abbrev windowTransition (f : X ⟶ Y) : F Y ⥤ F X :=
  (P.fullsubcategory.map f.op.toLoc).toFunctor

local notation "B" => windowTransition P

/-- The selected intersections are preserved by transitions, both as subobjects
and as modules. Only the arrows of the given diagram have to be tested. -/
structure PreservesWindow : Prop where
  mono {X Y : C} (f : X ⟶ Y) (M : F Y) :
    Mono ((pullback (S.map f)).map (window M t).arrow)
  eq_pulled {X Y : C} (f : X ⟶ Y) (M : F Y) :
    window ((B f).obj M) t = pulled (S.map f) (window M t)

variable {P t}

/-- A universal window of nonzero index suffices, without any condition on
the remaining intersections. The index may depend on the object. -/
theorem preservesWindow_of_forall
    (h : ∀ (X : C) (M : F X), ∃ r : ℤ, r ≠ 0 ∧ Window r (fun i ↦ M.obj.step i (t i))) :
    PreservesWindow P t where
  mono f M := by
    obtain ⟨r, hr, hw⟩ := h _ M
    rw [window_eq_iInf]
    exact hw.injective_of_ne_zero hr _
  eq_pulled f M := by
    obtain ⟨r, hr, hw⟩ := h _ M
    rw [window_eq_iInf, window_eq_iInf, hw.comparison_of_ne_zero hr]
    apply congrArg iInf
    funext i
    rw [pulled_eq_imageSubobject]
    exact A.labelledMap_obj_step f.op.toLoc M.obj i (t i)

/-- A nonzero universal window always gives a preserved intersection. -/
theorem preservesWindow_windowProperty (A : Pseudofunctor.MonoidFamily (overDiagram S))
    (t : I → G) {r : ℤ} (hr : r ≠ 0) : PreservesWindow (windowProperty A t r) t :=
  preservesWindow_of_forall fun _ M ↦
    ⟨r, hr, (windowProperty_iff A t r _ M.obj).mp M.property⟩

namespace PreservesWindow

variable (h : PreservesWindow P t)

include h in
/-- Identify the recomputed window with the pullback of the original one. -/
def comparison (f : X ⟶ Y) (M : F Y) :
    (window ((B f).obj M) t : (S.obj X).Modules) ≅
      (pullback (S.map f)).obj (window M t) :=
  @Subobject.isoOfEqMk _ _ _ _ (window ((B f).obj M) t)
    ((pullback (S.map f)).map (window M t).arrow) (h.mono f M) (by
      have := h.mono f M
      rw [h.eq_pulled, pulled_eq_imageSubobject, imageSubobject_mono]
      rfl)

@[reassoc (attr := simp)]
theorem comparison_inv_arrow (f : X ⟶ Y) (M : F Y) :
    (h.comparison f M).inv ≫ (window ((B f).obj M) t).arrow =
      (pullback (S.map f)).map (window M t).arrow := by
  erw [comparison, Subobject.isoOfEqMk_inv]
  exact @Subobject.ofMkLE_arrow _ _ _ _ _ (h.mono f M) _ _

@[reassoc (attr := simp)]
theorem comparison_hom_arrow (f : X ⟶ Y) (M : F Y) :
    (h.comparison f M).hom ≫ (pullback (S.map f)).map (window M t).arrow =
      (window ((B f).obj M) t).arrow := by
  have := h.mono f M
  erw [comparison, Subobject.isoOfEqMk_hom, Subobject.ofLEMk_comp]
  rfl

@[reassoc] theorem comparison_naturality (f : X ⟶ Y) {M N : F Y} (a : M ⟶ N) :
    (Mod.Labelled.windowIso t ((B f).map a).hom).hom ≫ (h.comparison f N).hom =
      (h.comparison f M).hom ≫ (pullback (S.map f)).map (Mod.Labelled.windowIso t a.hom).hom := by
  have := h.mono f N
  apply (cancel_mono ((pullback (S.map f)).map (window N t).arrow)).mp
  erw [Category.assoc, comparison_hom_arrow, Mod.Labelled.windowIso_hom_arrow,
    Category.assoc, ← Functor.map_comp, Mod.Labelled.windowIso_hom_arrow, Functor.map_comp,
    ← Category.assoc, comparison_hom_arrow]
  rfl

/-- The window comparison is natural in isomorphisms of filtered modules. -/
def naturality (f : X ⟶ Y) :
    B f ⋙ windowFunctor t ≅ windowFunctor t ⋙ pullback (S.map f) :=
  NatIso.ofComponents (fun M ↦ eqToIso (windowFunctor_obj t ((B f).obj M)) ≪≫
      h.comparison f M ≪≫
        (pullback (S.map f)).mapIso (eqToIso (windowFunctor_obj t M).symm)) fun {M N} a ↦ by
    rw [Functor.comp_map, windowFunctor_map,
      Functor.comp_map, windowFunctor_map]
    simp only [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, comparison_naturality_assoc, ← Functor.map_comp]

@[simp] theorem naturality_hom_app (f : X ⟶ Y) (M : F Y) :
    (h.naturality f).hom.app M =
      eqToHom (windowFunctor_obj t ((B f).obj M)) ≫
        (h.comparison f M).hom ≫
          (pullback (S.map f)).map (eqToHom (windowFunctor_obj t M).symm) := by rfl

@[simp] theorem naturality_inv_app (f : X ⟶ Y) (M : F Y) :
    (h.naturality f).inv.app M =
      (pullback (S.map f)).map (eqToHom (windowFunctor_obj t M)) ≫
        (h.comparison f M).inv ≫
          eqToHom (windowFunctor_obj t ((B f).obj M)).symm := by
  simp [naturality]

@[reassoc]
theorem naturality_hom_inclusion (f : X ⟶ Y) (M : F Y) :
    (h.naturality f).hom.app M ≫ (pullback (S.map f)).map (inclusion t M) =
      inclusion t ((B f).obj M) := by
  rw [naturality_hom_app, inclusion_eq, inclusion_eq, Category.assoc, Category.assoc,
    ← Functor.map_comp, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    comparison_hom_arrow]
  rfl

@[reassoc]
theorem naturality_inv_inclusion (f : X ⟶ Y) (M : F Y) :
    (h.naturality f).inv.app M ≫ inclusion t ((B f).obj M) =
      (pullback (S.map f)).map (inclusion t M) :=
  ((h.naturality f).app M).inv_comp_eq.mpr (h.naturality_hom_inclusion f M).symm

end PreservesWindow

end AlgebraicGeometry.Scheme.Modules.Filtration
