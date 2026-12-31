/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated

/-! # Ideals cutting out equality of points of a functor -/

public section

universe u v w t

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w) (ι : C ⥤ CommRingCat.{t})
    {A : C}

/-- The ideal `I` cuts out the locus where `x` and `y` agree, tested after
every morphism out of `A`. These are the individual witnesses in
`Functor.IsSeparated`. -/
structure IsAgreementIdeal (x y : F.obj A) (I : Ideal (ι.obj A)) : Prop where
  /-- The universal test for membership in the agreement locus. -/
  map_eq_iff {B : C} (f : A ⟶ B) :
    F.map f x = F.map f y ↔ I ≤ RingHom.ker (ι.map f).hom

variable {F ι} {x y : F.obj A} {I : Ideal (ι.obj A)}

namespace IsAgreementIdeal

/-- Agreement ideals pull back along arbitrary changes of test object. -/
theorem map (h : F.IsAgreementIdeal ι x y I) {B : C} (f : A ⟶ B) :
    F.IsAgreementIdeal ι (F.map f x) (F.map f y) (I.map (ι.map f).hom) := by
  constructor
  intro D g
  rw [← F.map_comp_apply, ← F.map_comp_apply, h.map_eq_iff, Ideal.map_le_iff_le_comap, ι.map_comp]
  rfl

/-- Reversing the two points preserves an agreement ideal. -/
theorem symm (h : F.IsAgreementIdeal ι x y I) : F.IsAgreementIdeal ι y x I :=
  ⟨fun f ↦ eq_comm.trans (h.map_eq_iff f)⟩

/-- The points already agree precisely when the ideal is zero. -/
theorem eq_iff (h : F.IsAgreementIdeal ι x y I) : x = y ↔ I = ⊥ := by
  have hi : RingHom.ker (RingHom.id (ι.obj A)) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id
  simpa [hi] using h.map_eq_iff (𝟙 A)

end IsAgreementIdeal

end CategoryTheory.Functor
