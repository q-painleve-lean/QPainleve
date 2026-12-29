/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.UncurryDiscrete

/-! # Equivalences varying over a discrete parameter -/

public section

namespace CategoryTheory

variable {I C D : Type*} [Category* C] [Category* D]

namespace Functor

/-- Apply the specified functor on each fibre and keep the parameter. -/
def overDiscrete (F : I → C ⥤ D) : Discrete I × C ⥤ Discrete I × D :=
  (CategoryTheory.Prod.fst _ _).prod' (uncurry.obj (Discrete.functor F))

variable (F : I → C ⥤ D)

@[simp] theorem overDiscrete_obj (p : Discrete I × C) :
    (overDiscrete F).obj p = (p.1, (F p.1.as).obj p.2) := by rfl

@[simp] theorem overDiscrete_map {i : Discrete I} {X Y : C} (a : X ⟶ Y) :
    (overDiscrete F).map (X := (i, X)) (Y := (i, Y)) ⟨𝟙 _, a⟩ =
      eqToHom (overDiscrete_obj F (i, X)) ≫
        (𝟙 i, (F i.as).map a) ≫ eqToHom (overDiscrete_obj F (i, Y)).symm := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  simp [overDiscrete, uncurry_obj_map]

/-- Assemble the comparison with the second projection after applying
a functor on each fibre. This only uses naturality within one fibre. -/
def isoOverDiscreteSnd (H : Discrete I × C ⥤ D)
    (e : ∀ i, CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H ≅ F i) :
    H ≅ overDiscrete F ⋙ CategoryTheory.Prod.snd _ _ := by
  refine NatIso.ofComponents (fun p ↦ (e p.1.as).app p.2) ?_
  rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ ⟨a, b⟩
  obtain rfl : i = j := Discrete.eq_of_hom a
  obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
  simpa [overDiscrete, uncurry_obj_map] using! (e i).hom.naturality b

@[simp] theorem isoOverDiscreteSnd_hom_app (H : Discrete I × C ⥤ D)
    (e : ∀ i, CategoryTheory.Prod.sectR (Discrete.mk i) C ⋙ H ≅ F i) (p : Discrete I × C) :
    (isoOverDiscreteSnd F H e).hom.app p =
      (e p.1.as).hom.app p.2 ≫ eqToHom (by simp) := by
  erw [eqToHom_refl, Category.comp_id]
  rfl

variable {J C' D' : Type*} [Category* C'] [Category* D'] (G : J → C' ⥤ D')
    (φ : Discrete I ⥤ Discrete J) (A : C ⥤ C') (B : D ⥤ D')
    (e : ∀ i, F i ⋙ B ≅ A ⋙ G (φ.obj (Discrete.mk i)).as)

/-- Transport a family over a map of parameters, allowing functors on
both the input and the output categories. -/
def overDiscreteCompIso :
    overDiscrete F ⋙ φ.prod B ≅ φ.prod A ⋙ overDiscrete G := by
  refine NatIso.ofComponents (fun p ↦ Iso.prod (Iso.refl _) ((e p.1.as).app p.2)) ?_
  rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ ⟨a, b⟩
  obtain rfl : i = j := Discrete.eq_of_hom a
  obtain rfl : a = 𝟙 _ := Subsingleton.elim _ _
  ext
  · exact Subsingleton.elim _ _
  · simpa [overDiscrete, uncurry_obj_map] using! (e i).hom.naturality b

@[simp] theorem overDiscreteCompIso_hom_app (p : Discrete I × C) :
    (overDiscreteCompIso F G φ A B e).hom.app p =
      eqToHom (by simp) ≫ CategoryTheory.Prod.mkHom (𝟙 (φ.obj p.1)) ((e p.1.as).hom.app p.2) ≫
        eqToHom (by simp) := by
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

end Functor

namespace Equivalence

variable (E : I → (C ≌ D))

/-- Assemble equivalences along a discrete parameter. The inverse uses
the specified fibrewise inverses, with no global choice of a preimage. -/
def overDiscrete : Discrete I × C ≌ Discrete I × D := by
  refine Equivalence.mk (Functor.overDiscrete fun i ↦ (E i).functor)
    (Functor.overDiscrete fun i ↦ (E i).inverse) ?_ ?_
  · refine NatIso.ofComponents (fun p ↦ Iso.prod (Iso.refl _) ((E p.1.as).unitIso.app p.2)) ?_
    rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ ⟨a, b⟩
    obtain rfl : i = j := Discrete.eq_of_hom a
    ext
    · exact Subsingleton.elim _ _
    · simp [Functor.overDiscrete, Functor.uncurry_obj_map]
  · refine NatIso.ofComponents (fun p ↦ Iso.prod (Iso.refl _) ((E p.1.as).counitIso.app p.2)) ?_
    rintro ⟨⟨i⟩, X⟩ ⟨⟨j⟩, Y⟩ ⟨a, b⟩
    obtain rfl : i = j := Discrete.eq_of_hom a
    ext
    · exact Subsingleton.elim _ _
    · simp [Functor.overDiscrete, Functor.uncurry_obj_map]

@[simp] theorem overDiscrete_functor :
    (overDiscrete E).functor = Functor.overDiscrete (fun i ↦ (E i).functor) := by rfl

@[simp] theorem overDiscrete_inverse :
    (overDiscrete E).inverse = Functor.overDiscrete (fun i ↦ (E i).inverse) := by rfl

end Equivalence

end CategoryTheory
