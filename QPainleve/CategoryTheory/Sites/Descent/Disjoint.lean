/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData

/-! # Descent data over disjoint families of monomorphisms

On diagonal overlaps the transitions are identities. On the other overlaps
we use uniqueness of morphisms, as holds by descent for the empty family.
-/

public section

open CategoryTheory Opposite Bicategory

universe u v w t

namespace CategoryTheory.Pseudofunctor

variable {C : Type u} [Category.{v} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, t})
    {ι : Type*} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

variable [∀ i, Mono (f i)]
    (hd : ∀ ⦃i j : ι⦄, i ≠ j → ∀ ⦃Y : C⦄ (a : Y ⟶ X i) (b : Y ⟶ X j), a ≫ f i = b ≫ f j →
      ∀ M N : F.obj (.mk (op Y)), Nonempty (Unique (M ⟶ N)))

private noncomputable def transition (x : ∀ i, F.obj (.mk (op (X i)))) {Y : C}
    {i j : ι} (a : Y ⟶ X i) (b : Y ⟶ X j) (hab : a ≫ f i = b ≫ f j) :
    (F.map a.op.toLoc).toFunctor.obj (x i) ⟶ (F.map b.op.toLoc).toFunctor.obj (x j) := by
  classical
  by_cases h : i = j
  · subst j
    exact eqToHom (by rw [(cancel_mono (f i)).mp hab])
  · exact (hd h a b hab _ _).some.default

private theorem transition_self (x : ∀ i, F.obj (.mk (op (X i)))) {Y : C}
    {i : ι} (a : Y ⟶ X i) : F.transition hd x a a rfl = 𝟙 _ := by
  simp [transition]

/-- A family of local objects along monomorphisms defines descent data when
each off-diagonal overlap has a unique morphism between any two objects. -/
noncomputable def DescentData.ofDisjoint (x : ∀ i, F.obj (.mk (op (X i)))) : F.DescentData f where
  obj := x
  hom _ _ _ _ a b ha hb := F.transition hd x a b (ha.trans hb.symm)
  pullHom_hom Y' Y g q q' hq i j a b ha hb ga gb hga hgb := by
    subst ga gb
    by_cases h : i = j
    · subst j
      obtain rfl := (cancel_mono (f i)).mp (ha.trans hb.symm)
      simp [transition_self, LocallyDiscreteOpToCat.pullHom]
    · have h' (M N : F.obj (.mk (op Y'))) :=
        (hd h (g ≫ a) (g ≫ b) (by simp [Category.assoc, ha, hb]) M N).some
      exact Subsingleton.elim _ _
  hom_self _ _ _ a _ := F.transition_self hd x a
  hom_comp Y q i j k a b c ha hb hc := by
    by_cases hij : i = j
    · subst j
      obtain rfl := (cancel_mono (f i)).mp (ha.trans hb.symm)
      simp [transition_self]
    · have h (M N : F.obj (.mk (op Y))) := (hd hij a b (ha.trans hb.symm) M N).some
      exact Subsingleton.elim _ _

/-- The descent datum restricts to the given object on each piece. -/
@[simp]
theorem DescentData.ofDisjoint_obj (x : ∀ i, F.obj (.mk (op (X i)))) (i : ι) :
    (DescentData.ofDisjoint F hd x).obj i = x i := (rfl)

end CategoryTheory.Pseudofunctor
