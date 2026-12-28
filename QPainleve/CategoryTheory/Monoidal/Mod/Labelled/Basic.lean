/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import Mathlib.CategoryTheory.IsoCat
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Subobject.Basic
public import QPainleve.Algebra.Module.Filtration.Shift

/-!
# Modules with labelled families of subobjects
-/

public noncomputable section

open QPainleve

namespace CategoryTheory.Mod

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- A module and labelled subobjects. -/
structure Labelled (I G : Type*) (B : C) [MonObj B] where
  /-- The module with its action. -/
  W : Mod C B
  /-- A subobject at each label and index. -/
  step : I → G → Subobject W.X

namespace Labelled
variable {B : C} [MonObj B] {I G : Type*}

/-- Module isomorphisms carrying every step onto its counterpart. -/
@[ext] structure Arrow (X Z : Labelled I G B) where
  /-- The isomorphism intertwining the two actions. -/
  iso : X.W ≅ Z.W
  map_step : ∀ i n, Subobject.mapIsoToOrderIso ((Mod.forget B).mapIso iso)
    (X.step i n) = Z.step i n

instance : Groupoid (Labelled I G B) where
  Hom := Arrow
  id X := ⟨Iso.refl _, fun i n ↦ Subobject.map_id _⟩
  comp f g := ⟨f.iso ≪≫ g.iso, fun i n ↦ by
    refine (Subobject.map_comp ((Mod.forget B).mapIso f.iso).hom
      ((Mod.forget B).mapIso g.iso).hom _).trans ?_
    exact (congrArg (Subobject.mapIsoToOrderIso ((Mod.forget B).mapIso g.iso))
      (f.map_step i n)).trans (g.map_step i n)⟩
  id_comp f := Arrow.ext (by simp)
  comp_id f := Arrow.ext (by simp)
  assoc f g h := Arrow.ext (by simp)
  inv f := ⟨f.iso.symm, fun i n ↦ by
    rw [← f.map_step i n]
    exact (Subobject.mapIsoToOrderIso
      ((Mod.forget B).mapIso f.iso)).symm_apply_apply _⟩
  inv_comp f := Arrow.ext (by simp)
  comp_inv f := Arrow.ext (by simp)

variable {X Z V : Labelled I G B}

/-- Two arrows agree when they induce the same module isomorphism. -/
@[ext] theorem hom_ext {f g : X ⟶ Z} (h : f.iso = g.iso) : f = g := Arrow.ext h

/-- A module isomorphism lifts uniquely if and only if it identifies every pair of steps. -/
theorem existsUnique_hom_iff (g : X.W ≅ Z.W) :
    (∃! a : X ⟶ Z, a.iso = g) ↔ ∀ i n,
      Subobject.mapIsoToOrderIso ((Mod.forget B).mapIso g) (X.step i n) = Z.step i n := by
  refine ⟨?_, fun h ↦ ⟨⟨g, h⟩, rfl, fun _ he ↦ hom_ext he⟩⟩
  rintro ⟨a, rfl, _⟩
  exact a.map_step

/-- Restricting to any full subcategory of labelled modules adds no conditions
to the unique lifting criterion for an underlying isomorphism. -/
theorem existsUnique_hom_iff_fullSubcategory (P : ObjectProperty (Labelled I G B))
    {X Z : P.FullSubcategory} (g : X.obj.W ≅ Z.obj.W) :
    (∃! a : X ⟶ Z, a.hom.iso = g) ↔ ∀ i n,
      Subobject.mapIsoToOrderIso ((Mod.forget B).mapIso g)
        (X.obj.step i n) = Z.obj.step i n := by
  rw [← existsUnique_hom_iff (X := X.obj) (Z := Z.obj) g]
  exact P.fullyFaithfulι.homEquiv.existsUnique_congr fun _ ↦ Iff.rfl

/-- Transport the labelled steps to another module along an isomorphism. -/
@[expose, simps! W step]
def transport (X : Labelled I G B) {W : Mod C B} (g : X.W ≅ W) : Labelled I G B :=
  ⟨W, fun i n ↦ Subobject.mapIsoToOrderIso ((Mod.forget B).mapIso g) (X.step i n)⟩

/-- The transporting module isomorphism identifies the labelled objects. -/
def transportIso (X : Labelled I G B) {W : Mod C B} (g : X.W ≅ W) : X ≅ X.transport g :=
  (Groupoid.isoEquivHom _ _).symm ⟨g, fun _ _ ↦ rfl⟩

@[simp] theorem transportIso_hom_iso (X : Labelled I G B) {W : Mod C B} (g : X.W ≅ W) :
    (X.transportIso g).hom.iso = g := by rfl

@[simp] theorem transportIso_inv_iso (X : Labelled I G B) {W : Mod C B} (g : X.W ≅ W) :
    (X.transportIso g).inv.iso = g.symm := by rfl

@[simp] theorem id_iso (X : Labelled I G B) : (𝟙 X : X ⟶ X).iso = Iso.refl _ := by rfl

@[simp] theorem comp_iso (f : X ⟶ Z) (g : Z ⟶ V) :
    (f ≫ g).iso = f.iso ≪≫ g.iso := by rfl

@[simp] theorem inv_iso (f : X ⟶ Z) : (CategoryTheory.inv f).iso = f.iso.symm := by
  rw [← Groupoid.inv_eq_inv]
  rfl

/-- Forget all steps and retain the underlying module. -/
@[expose, simps! obj map]
def forget : Labelled I G B ⥤ Mod C B where
  obj X := X.W
  map f := f.iso.hom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (forget (B := B) (I := I) (G := G)).Faithful where
  map_injective h := Arrow.ext (Iso.ext h)

section

variable {D : Type*} [Category* D] {P : ObjectProperty (Labelled I G B)}
    {F H : D ⥤ P.FullSubcategory}
    (E : {α : ∀ X, (F.obj X).obj.W ≅ (H.obj X).obj.W //
      ∀ {X Z} (f : X ⟶ Z), (F.map f).hom.iso.hom ≫ (α Z).hom =
        (α X).hom ≫ (H.map f).hom.iso.hom})
    (hx : ∀ X, (F.obj X).obj.W.X = (H.obj X).obj.W.X)
    (hi : ∀ X, (E.val X).hom.hom = eqToHom (hx X))
    (hs : ∀ X (i : I) (n : G), Subobject.mapIsoToOrderIso (eqToIso (hx X))
      ((F.obj X).obj.step i n) = (H.obj X).obj.step i n)

include E hx hi hs in
/-- A natural comparison of the modules lifts to a full subcategory of labelled modules
when its maps identify the carriers by equality and retain the labelled steps. -/
def liftComparison : F ≅ H := by
  refine NatIso.ofComponents (fun X ↦ ?_) ?_
  · refine ObjectProperty.isoMk _ ((Groupoid.isoEquivHom (F.obj X).obj (H.obj X).obj).symm
      ⟨E.val X, fun i n ↦ ?_⟩)
    have he : (Mod.forget _).mapIso (E.val X) = eqToIso (hx X) := Iso.ext (hi X)
    exact (congrArg (fun z ↦ Subobject.mapIsoToOrderIso z ((F.obj X).obj.step i n))
      he).trans (hs X i n)
  · intro X Z f
    apply ObjectProperty.hom_ext
    apply hom_ext
    exact Iso.ext (E.property f)

/-- The lifted comparison acts on carriers by the given equality. -/
theorem liftComparison_hom_app_hom (X : D) :
    ((liftComparison E hx hi hs).hom.app X).hom.iso.hom.hom =
      eqToHom (hx X) := hi X

/-- The inverse comparison acts by the reverse equality. -/
theorem liftComparison_inv_app_hom (X : D) :
    ((liftComparison E hx hi hs).inv.app X).hom.iso.hom.hom =
      eqToHom (hx X).symm := by
  have he : (Mod.forget _).mapIso (E.val X) = eqToIso (hx X) := Iso.ext (hi X)
  exact congrArg Iso.inv he

end

/-- Reindex the steps independently at each label. -/
@[simps! obj_W obj_step map_iso, expose]
def shift [Add G] (h : I → G) : Labelled I G B ⥤ Labelled I G B where
  obj X := ⟨X.W, shiftSteps h X.step⟩
  map f := ⟨f.iso, fun i n ↦ by
    simpa only [shiftSteps_apply] using f.map_step i (n + h i)⟩
  map_id _ := Arrow.ext rfl
  map_comp _ _ := Arrow.ext rfl

/-- The zero shift is the identity functor. -/
@[simp] theorem shift_zero [AddZeroClass G] :
    shift (B := B) (0 : I → G) = 𝟭 _ := by
  refine Functor.ext (fun X ↦ ?_) ?_
  · change Labelled.mk X.W (shiftSteps 0 X.step) = X
    simp
  · intro X Z f
    apply forget.map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- Successive translations act by the sum, with the last shift on the left. -/
theorem shift_comp [AddSemigroup G] (h k : I → G) :
    shift (B := B) h ⋙ shift k = shift (k + h) := by
  refine Functor.ext (fun X ↦ ?_) ?_
  · change Labelled.mk X.W (shiftSteps k (shiftSteps h X.step)) = _
    rw [shiftSteps_add]
    rfl
  · intro X Z f
    apply forget.map_injective
    rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    rfl

/-- A functor equality acts on the carrier by transport along the carrier equality. -/
theorem forget_map_eqToHom_app {D : Type*} [Category* D] {F H : D ⥤ Labelled I G B}
    (p : F = H) (X : D) (h : (F.obj X).W.X = (H.obj X).W.X) :
    ((eqToHom p).app X).iso.hom.hom = eqToHom h := by
  let U := forget (I := I) (G := G) ⋙ Mod.forget B
  change U.map ((eqToHom p).app X) = _
  rw [eqToHom_app, eqToHom_map]
  rfl

/-- Reindexing by the opposite family is inverse to reindexing. -/
@[expose] def shiftEquivalence [AddGroup G] (h : I → G) : Labelled I G B ≌ Labelled I G B :=
  IsoCat.toEquivalence
    { functor := shift h
      inverse := shift (-h)
      unit_eq := by rw [shift_comp, neg_add_cancel, shift_zero]
      counit_eq := by rw [shift_comp, add_neg_cancel, shift_zero] }

@[simp] theorem shiftEquivalence_functor [AddGroup G] (h : I → G) :
    (shiftEquivalence (B := B) h).functor = shift h := by rfl

@[simp] theorem shiftEquivalence_inverse [AddGroup G] (h : I → G) :
    (shiftEquivalence (B := B) h).inverse = shift (-h) := by rfl

@[simp] theorem shiftEquivalence_unitIso_hom_app_hom [AddGroup G] (h : I → G) (X : Labelled I G B) :
    ((shiftEquivalence h).unitIso.hom.app X).iso.hom.hom = 𝟙 X.W.X :=
  forget_map_eqToHom_app (F := 𝟭 _) (H := shift h ⋙ shift (-h))
    (by rw [shift_comp, neg_add_cancel, shift_zero]) X rfl

@[simp] theorem shiftEquivalence_unitIso_inv_app_hom [AddGroup G] (h : I → G) (X : Labelled I G B) :
    ((shiftEquivalence h).unitIso.inv.app X).iso.hom.hom = 𝟙 X.W.X :=
  forget_map_eqToHom_app (F := shift h ⋙ shift (-h)) (H := 𝟭 _)
    (by rw [shift_comp, neg_add_cancel, shift_zero]) X rfl

@[simp] theorem shiftEquivalence_counitIso_hom_app_hom [AddGroup G] (h : I → G)
    (X : Labelled I G B) :
    ((shiftEquivalence h).counitIso.hom.app X).iso.hom.hom = 𝟙 X.W.X :=
  forget_map_eqToHom_app (F := shift (-h) ⋙ shift h) (H := 𝟭 _)
    (by rw [shift_comp, add_neg_cancel, shift_zero]) X rfl

@[simp] theorem shiftEquivalence_counitIso_inv_app_hom [AddGroup G] (h : I → G)
    (X : Labelled I G B) :
    ((shiftEquivalence h).counitIso.inv.app X).iso.hom.hom = 𝟙 X.W.X :=
  forget_map_eqToHom_app (F := 𝟭 _) (H := shift (-h) ⋙ shift h)
    (by rw [shift_comp, add_neg_cancel, shift_zero]) X rfl

end Labelled

end CategoryTheory.Mod
