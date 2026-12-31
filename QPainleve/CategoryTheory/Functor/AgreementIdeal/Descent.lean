/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.AgreementIdeal

/-! # Testing agreement ideals after a change of base -/

public section

universe u v w t

namespace CategoryTheory.Functor.IsAgreementIdeal

variable {C : Type u} [Category.{v} C] {F : C ⥤ Type w} {ι : C ⥤ CommRingCat.{t}}
    {A B : C} {x y : F.obj A} {I : Ideal (ι.obj A)} {f : A ⟶ B}

/-- To test the agreement ideal after a change of base, it suffices that
every test map admits a commutative square whose new change of base
reflects both equality of points and vanishing of scalars. -/
theorem of_map
    (h : F.IsAgreementIdeal ι (F.map f x) (F.map f y) (I.map (ι.map f).hom))
    (hf : ∀ ⦃D : C⦄ (g : A ⟶ D), ∃ (E : C) (i : B ⟶ E) (j : D ⟶ E),
      f ≫ i = g ≫ j ∧ Function.Injective (F.map j) ∧ Function.Injective (ι.map j).hom) :
    F.IsAgreementIdeal ι x y I := by
  constructor
  intro D g
  obtain ⟨_, i, j, he, hF, hι⟩ := hf g
  rw [← hF.eq_iff, ← F.map_comp_apply, ← F.map_comp_apply, ← he,
    F.map_comp_apply, F.map_comp_apply, h.map_eq_iff, Ideal.map_le_iff_le_comap]
  change I ≤ RingHom.ker ((ι.map i).hom.comp (ι.map f).hom) ↔ _
  rw [← CommRingCat.hom_comp, ← ι.map_comp, he, ι.map_comp,
    CommRingCat.hom_comp, RingHom.ker_comp_of_injective _ hι]

end CategoryTheory.Functor.IsAgreementIdeal
