/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj

/-! # Isomorphisms and pullbacks of local-image sieves -/

public section

open CategoryTheory Opposite Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans

universe v' u' v u

namespace CategoryTheory.Pseudofunctor.StrongTrans

variable {C : Type u} [Category.{v} C] {F G : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (η : F ⟶ G) {U V : C}

/-- Isomorphic objects lift over the same arrows. -/
theorem localImageSieve_eq_of_iso {x y : G.obj (.mk (op U))} (e : x ≅ y) :
    η.localImageSieve x = η.localImageSieve y := by
  ext T f
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso ((G.map f.op.toLoc).toFunctor.mapIso e)

/-- Pulling back an object pulls back its local-image sieve. -/
theorem localImageSieve_map (x : G.obj (.mk (op U))) (f : V ⟶ U) :
    η.localImageSieve ((G.map f.op.toLoc).toFunctor.obj x) =
      (η.localImageSieve x).pullback f := by
  ext T g
  change η.localImageSieve _ g ↔ η.localImageSieve x (g ≫ f)
  rw [η.mem_localImageSieve_iff, η.mem_localImageSieve_iff]
  exact (η.app _).toFunctor.essImage.prop_iff_of_iso
    ((Cat.Hom.toNatIso (G.mapComp f.op.toLoc g.op.toLoc)).app x).symm

end CategoryTheory.Pseudofunctor.StrongTrans

/-- Arrows representing a sieve and its pullback form a cartesian square.
Membership of the representatives ensures that every composite through them
belongs to the corresponding sieve, where factorization is unique. -/
theorem CategoryTheory.Sieve.exists_isPullback {C : Type u} [Category.{v} C] {U V X Y : C}
    (S : Sieve U) (f : V ⟶ U) (i : X ⟶ U) (j : Y ⟶ V)
    (hi : S i) (hj : S.pullback f j)
    (li : ∀ ⦃T⦄ (a : T ⟶ U), S a → ∃! b : T ⟶ X, b ≫ i = a)
    (lj : ∀ ⦃T⦄ (a : T ⟶ V), S.pullback f a → ∃! b : T ⟶ Y, b ≫ j = a) :
    ∃ g : Y ⟶ X, IsPullback j g f i := by
  obtain ⟨g, hg, -⟩ := li (j ≫ f) hj
  refine ⟨g, IsPullback.mk' hg.symm ?_ ?_⟩
  · intro T l l' h _
    exact (lj _ ((S.pullback f).downward_closed hj l)).unique rfl h.symm
  · intro T a b hab
    have ha : S (a ≫ f) := hab.symm ▸ S.downward_closed hi b
    obtain ⟨l, hl, -⟩ := lj a ha
    refine ⟨l, hl, (li _ ha).unique ?_ hab.symm⟩
    rw [Category.assoc, hg, ← Category.assoc, hl]
