/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Cat.Monoidal

/-!
# Precomposing a monoidal pseudofunctor
-/

public section

open CategoryTheory Bicategory

namespace CategoryTheory.Pseudofunctor

universe u v

variable {B C : Type*} [Bicategory B] [Bicategory C]
    (S : B ⥤ᵖ C) (F : C ⥤ᵖ Cat.{v, u})
    [∀ X, MonoidalCategory (F.obj X)]

instance compMonoidalCategory (X : B) : MonoidalCategory ((S.comp F).obj X) :=
  inferInstanceAs (MonoidalCategory (F.obj (S.obj X)))

instance compLaxMonoidal [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.LaxMonoidal]
    {X Y : B} (f : X ⟶ Y) : ((S.comp F).map f).toFunctor.LaxMonoidal :=
  inferInstanceAs (F.map (S.map f)).toFunctor.LaxMonoidal

variable [∀ {X Y} (f : X ⟶ Y), (F.map f).toFunctor.Monoidal]

instance compMonoidal {X Y : B} (f : X ⟶ Y) : ((S.comp F).map f).toFunctor.Monoidal :=
  inferInstanceAs (F.map (S.map f)).toFunctor.Monoidal

variable [F.IsMonoidal]

/-- The unit of a monoidal pseudofunctor is a monoidal transformation. -/
theorem isMonoidal_mapId_hom (X : C) :
    NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj X)) (F.mapId X).hom.toNatTrans :=
  ⟨IsMonoidal.ε_comp_mapId_hom_app X,
    fun M N ↦ (IsMonoidal.μ_comp_mapId_hom_app M N).trans (Category.comp_id _).symm⟩

/-- The composition comparison of a monoidal pseudofunctor is monoidal. -/
theorem isMonoidal_mapComp_hom {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (F₂ := (F.map f).toFunctor ⋙ (F.map g).toFunctor)
      (F.mapComp f g).hom.toNatTrans :=
  ⟨IsMonoidal.ε_comp_mapComp_hom_app f g, IsMonoidal.μ_comp_mapComp_hom_app f g⟩

/-- Pulling a monoidal pseudofunctor back along any pseudofunctor preserves
monoidality, including the unit and composition comparisons. -/
instance compIsMonoidal : (S.comp F).IsMonoidal := by
  refine IsMonoidal.of_natTrans ?_ ?_ ?_
  · intro X
    let : NatTrans.IsMonoidal (F₂ := 𝟭 (F.obj (S.obj X)))
        (F.mapId (S.obj X)).hom.toNatTrans :=
      F.isMonoidal_mapId_hom (S.obj X)
    exact inferInstanceAs (NatTrans.IsMonoidal
      (F₂ := 𝟭 (F.obj (S.obj X)))
      ((F.map₂ (S.mapId X).hom).toNatTrans ≫ (F.mapId (S.obj X)).hom.toNatTrans))
  · intro X Y Z f g
    let : NatTrans.IsMonoidal (F₂ := (F.map (S.map f)).toFunctor ⋙ (F.map (S.map g)).toFunctor)
        (F.mapComp (S.map f) (S.map g)).hom.toNatTrans :=
      F.isMonoidal_mapComp_hom (S.map f) (S.map g)
    exact inferInstanceAs (NatTrans.IsMonoidal
      (F₂ := (F.map (S.map f)).toFunctor ⋙ (F.map (S.map g)).toFunctor)
      ((F.map₂ (S.mapComp f g).hom).toNatTrans ≫
        (F.mapComp (S.map f) (S.map g)).hom.toNatTrans))
  · intro X Y f g η
    exact IsMonoidal.isMonoidal_map₂ (S.map₂ η)

end CategoryTheory.Pseudofunctor
