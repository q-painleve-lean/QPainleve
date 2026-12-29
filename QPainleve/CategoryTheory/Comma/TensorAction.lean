/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Splitting off a monoidal groupoid

Let `F : C ⥤ D` be equivariant for a family of autoequivalences of `C` indexed by
a monoidal groupoid `D` acting on itself by right tensor product. If right tensoring
is fully faithful, the action identifies the product of the fiber over the unit
and `D` with `C`. No compatibility with iterated tensor products is needed.
-/

public noncomputable section

namespace CategoryTheory.Functor

open MonoidalCategory

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Groupoid.{v₂} D] [MonoidalCategory D]
    (F : C ⥤ D) (T : D ⥤ C ⥤ C)

/-- Apply the family of endofunctors to the fiber over the tensor unit. -/
def tensorAction : CostructuredArrow F (𝟙_ D) × D ⥤ C :=
  (CostructuredArrow.proj F (𝟙_ D)).prod (𝟭 D) ⋙ Functor.uncurry.obj T.flip

theorem tensorAction_def :
    F.tensorAction T =
      (CostructuredArrow.proj F (𝟙_ D)).prod (𝟭 D) ⋙ Functor.uncurry.obj T.flip := (rfl)

local notation "P" => CostructuredArrow F (𝟙_ D) × D

@[simp] theorem tensorAction_obj (X : P) :
    (tensorAction F T).obj X = (T.obj X.2).obj X.1.left := by rfl

@[simp] theorem tensorAction_map {X Y : P} (f : X ⟶ Y) :
    (tensorAction F T).map f =
      eqToHom (tensorAction_obj F T X) ≫ (T.map f.2).app X.1.left ≫
        (T.obj Y.2).map f.1.left ≫ eqToHom (tensorAction_obj F T Y).symm := by
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  simp [tensorAction]

variable (e : ∀ L, F ⋙ tensorRight L ≅ T.obj L ⋙ F)
    (he : ∀ {L K} (g : L ⟶ K) (X : C),
      F.obj X ◁ g ≫ (e K).hom.app X = (e L).hom.app X ≫ F.map ((T.map g).app X))

/-- The comparison at an object of the product. -/
private def tensorActionComparison (X : P) : F.obj ((T.obj X.2).obj X.1.left) ≅ X.2 :=
  ((e X.2).app X.1.left).symm ≪≫ whiskerRightIso (asIso X.1.hom) X.2 ≪≫ λ_ X.2

include he in
private theorem comparison_iff {X Y : P} (f : X.1.left ⟶ Y.1.left) (g : X.2 ⟶ Y.2) :
    F.map ((T.map g).app X.1.left ≫ (T.obj Y.2).map f) ≫ (tensorActionComparison F T e Y).hom =
      (tensorActionComparison F T e X).hom ≫ g ↔
    (F.map f ≫ Y.1.hom) ▷ Y.2 = X.1.hom ▷ Y.2 := by
  change _ ≫ (e Y.2).inv.app Y.1.left ≫ Y.1.hom ▷ Y.2 ≫ (λ_ Y.2).hom =
    ((e X.2).inv.app X.1.left ≫ X.1.hom ▷ X.2 ≫ (λ_ X.2).hom) ≫ g ↔ _
  have hn := (e Y.2).hom.naturality f
  change F.map f ▷ Y.2 ≫ _ = _ ≫ F.map ((T.obj Y.2).map f) at hn
  rw [← cancel_epi ((e X.2).hom.app X.1.left), F.map_comp, Category.assoc,
    ← Category.assoc _ (F.map ((T.map g).app X.1.left)), ← he, Category.assoc,
    ← Category.assoc _ (F.map ((T.obj Y.2).map f)), ← hn]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← leftUnitor_naturality,
    ← whisker_exchange_assoc, comp_whiskerRight, cancel_epi]
  rw [← Category.assoc, cancel_mono]

/-- The trivialization of the first factor identifies the image under `F` with the second. -/
def tensorActionCompIso (he : ∀ {L K} (g : L ⟶ K) (X : C),
    F.obj X ◁ g ≫ (e K).hom.app X = (e L).hom.app X ≫ F.map ((T.map g).app X)) :
    tensorAction F T ⋙ F ≅ Prod.snd _ _ :=
  NatIso.ofComponents (tensorActionComparison F T e) fun {X Y} f ↦ by
    rw [Functor.comp_map, tensorAction_map, Prod.snd_map]
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    exact (comparison_iff F T e he (X := X) (Y := Y) f.1.left f.2).mpr
      (by rw [CostructuredArrow.w f.1])

@[simp] theorem tensorActionCompIso_hom_app (X : P) :
    (tensorActionCompIso F T e he).hom.app X =
      F.map (eqToHom (tensorAction_obj F T X)) ≫
        (e X.2).inv.app X.1.left ≫ X.1.hom ▷ X.2 ≫ (λ_ X.2).hom := by
  erw [eqToHom_refl, Functor.map_id, Category.id_comp]
  rfl

@[simp] theorem tensorActionCompIso_inv_app (X : P) :
    (tensorActionCompIso F T e he).inv.app X =
      (λ_ X.2).inv ≫ CategoryTheory.inv X.1.hom ▷ X.2 ≫ (e X.2).hom.app X.1.left ≫
        F.map (eqToHom (tensorAction_obj F T X).symm) := by
  erw [eqToHom_refl, Functor.map_id, Category.comp_id]
  change (tensorActionComparison F T e X).inv = _
  simp [tensorActionComparison]
  rfl

include e he in
/-- Equivariant autoequivalences split off the monoidal groupoid as a direct factor. -/
theorem isEquivalence_tensorAction [∀ L, (T.obj L).IsEquivalence]
    [∀ L : D, (tensorRight L).Full] [∀ L : D, (tensorRight L).Faithful] :
    (tensorAction F T).IsEquivalence where
  faithful := by
    constructor
    intro X Y f g h
    have n := (tensorActionCompIso F T e he).hom.naturality
    have h₂ : f.2 = g.2 := by
      apply (cancel_epi ((tensorActionCompIso F T e he).hom.app X)).mp
      exact (n f).symm.trans ((congrArg (fun t ↦ F.map t ≫ _) h).trans (n g))
    rw [tensorAction_map, tensorAction_map, h₂] at h
    erw [eqToHom_refl, Category.id_comp, Category.id_comp, eqToHom_refl, Category.comp_id,
      Category.comp_id] at h
    exact Prod.hom_ext
      (CostructuredArrow.ext _ _ ((T.obj Y.2).map_injective ((cancel_epi _).mp h))) h₂
  full := by
    constructor
    intro X Y k
    change (T.obj X.2).obj X.1.left ⟶ (T.obj Y.2).obj Y.1.left at k
    let a := tensorActionComparison F T e
    let g := (a X).inv ≫ F.map k ≫ (a Y).hom
    let f := (T.obj Y.2).preimage (CategoryTheory.inv ((T.map g).app X.1.left) ≫ k)
    have hk : (T.map g).app X.1.left ≫ (T.obj Y.2).map f = k := by
      rw [show (T.obj Y.2).map f = _ from Functor.map_preimage _ _, IsIso.hom_inv_id_assoc]
    have hf : F.map f ≫ Y.1.hom = X.1.hom := by
      apply (tensorRight Y.2).map_injective
      apply (comparison_iff F T e he (X := X) (Y := Y) f g).mp
      rw [hk]
      exact (Iso.hom_inv_id_assoc (a X) _).symm
    refine ⟨Prod.mkHom (CostructuredArrow.homMk f hf) g, ?_⟩
    rw [tensorAction_map]
    erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
    exact hk
  essSurj := by
    constructor
    intro X
    let L := F.obj X
    let Y := (T.obj L).objPreimage X
    let i := (T.obj L).objObjPreimageIso X
    let t : F.obj Y ⟶ 𝟙_ D := (tensorRight L).preimage
      ((e L).hom.app Y ≫ F.map i.hom ≫ (λ_ L).inv)
    exact ⟨(CostructuredArrow.mk t, L), ⟨i⟩⟩

end CategoryTheory.Functor
