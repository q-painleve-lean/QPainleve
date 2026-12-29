/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Functor.Currying

/-! # Isomorphisms and fully faithful functors indexed by a discrete category -/

public section

namespace CategoryTheory.Functor

variable {C D I : Type*} [Category* C] [Category* D] (F : I → C ⥤ D)

/-- On one fibre of a discrete family, uncurrying acts by the
corresponding component functor. -/
@[simp↓]
theorem uncurry_discrete_map (i : I) {X Y : C} (a : (Discrete.mk i, X) ⟶ (Discrete.mk i, Y)) :
    (uncurry.obj (Discrete.functor F)).map a = (F i).map a.2 := by
  simp only [uncurry_obj_map, Discrete.functor_map, NatTrans.id_app,
    Category.id_comp, Discrete.functor_obj]

/-- A natural isomorphism on each fibre of a discrete parameter category
assembles to a natural isomorphism on the entire product. -/
def isoByFiber {H K : Discrete I × C ⥤ D}
    (e : ∀ i : Discrete I, (curry.obj H).obj i ≅ (curry.obj K).obj i) : H ≅ K :=
  fullyFaithfulCurry.preimageIso (Discrete.natIso e)

@[simp] theorem isoByFiber_hom_app {H K : Discrete I × C ⥤ D}
    (e : ∀ i : Discrete I, (curry.obj H).obj i ≅ (curry.obj K).obj i) (p : Discrete I × C) :
    (isoByFiber e).hom.app p = (e p.1).hom.app p.2 := by
  exact congrArg (fun t ↦ (t.app p.1).app p.2)
    (fullyFaithfulCurry.map_preimage (Discrete.natIso e).hom)

@[simp] theorem isoByFiber_inv_app {H K : Discrete I × C ⥤ D}
    (e : ∀ i : Discrete I, (curry.obj H).obj i ≅ (curry.obj K).obj i) (p : Discrete I × C) :
    (isoByFiber e).inv.app p = (e p.1).inv.app p.2 := by
  exact congrArg (fun t ↦ (t.app p.1).app p.2)
    (fullyFaithfulCurry.map_preimage (Discrete.natIso e).inv)

/-- Faithfulness may be tested in each component since there are no
arrows between different indices. -/
instance faithful_uncurry_discrete [∀ i, (F i).Faithful] :
    (uncurry.obj (Discrete.functor F)).Faithful where
  map_injective := by
    rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ a b h
    obtain rfl : i = j := Discrete.eq_of_hom a.1
    ext
    · exact Subsingleton.elim _ _
    · apply (F i).map_injective
      simpa only [uncurry_discrete_map] using h

/-- For a family of full functors the only obstruction to fullness
is the existence of arrows between the images of distinct indices. -/
theorem full_uncurry_discrete_iff [∀ i, (F i).Full] :
    (uncurry.obj (Discrete.functor F)).Full ↔
      ∀ i j X Y, ((F i).obj X ⟶ (F j).obj Y) → i = j := by
  constructor
  · intro h i j X Y a
    obtain ⟨b, -⟩ := (uncurry.obj (Discrete.functor F)).map_surjective
      (X := (Discrete.mk i, X)) (Y := (Discrete.mk j, Y)) a
    exact Discrete.eq_of_hom b.1
  · intro h
    constructor
    rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ a
    obtain rfl := h i j X Y a
    obtain ⟨b, hb⟩ := (F i).map_surjective (X := X) (Y := Y) a
    exact ⟨⟨𝟙 _, b⟩, by simpa only [uncurry_discrete_map] using hb⟩

variable {E : Type*} [Category* E] (G : D ⥤ E) (H : Discrete I × C ⥤ E)

/-- A comparison after applying a common functor can be made independently
at each index. The target may itself depend on the index. -/
def uncurryDiscreteCompIso
    (e : ∀ i, F i ⋙ G ≅ CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H) :
    uncurry.obj (Discrete.functor F) ⋙ G ≅ H := by
  refine NatIso.ofComponents (fun p ↦ (e p.1.as).app p.2) ?_
  rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ ⟨a, b⟩
  obtain rfl : i = j := Discrete.eq_of_hom a
  obtain rfl : a = 𝟙 (Discrete.mk i) := Subsingleton.elim _ _
  simpa only [comp_map, uncurry_discrete_map] using! (e i).hom.naturality b

@[simp] theorem uncurryDiscreteCompIso_hom_app
    (e : ∀ i, F i ⋙ G ≅ CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H)
    (p : Discrete I × C) :
    (uncurryDiscreteCompIso F G H e).hom.app p = (e p.1.as).hom.app p.2 := by rfl

@[simp] theorem uncurryDiscreteCompIso_inv_app
    (e : ∀ i, F i ⋙ G ≅ CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H)
    (p : Discrete I × C) :
    (uncurryDiscreteCompIso F G H e).inv.app p = (e p.1.as).inv.app p.2 := by rfl

end CategoryTheory.Functor
