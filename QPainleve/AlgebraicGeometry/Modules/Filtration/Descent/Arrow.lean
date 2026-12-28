/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Image
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import QPainleve.CategoryTheory.Monoidal.Mod.Labelled.Comap
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent

/-! # Local detection of arrows of labelled modules -/

public noncomputable section

open CategoryTheory MonoidalCategory
open CategoryTheory.Mod (Labelled)
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.Scheme.Modules.Filtration

universe u

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ l, T l ⟶ Y)
    (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {I : Type*} {A : Y.Modules} [MonObj A] {B : ∀ l, (T l).Modules} [∀ l, MonObj (B l)]
    (a : ∀ l, B l ⟶ (pullback (f l)).obj A) [∀ l, IsMonHom (a l)]

include hf in
/-- Lifting an isomorphism of labelled modules can be tested after pullback and
restriction of scalars on a covering family. -/
theorem existsUnique_hom_iff_forall_pullLabelled {G : Type*} {X Z : Labelled I G A}
    (g : X.W ≅ Z.W) :
    (∃! t : X ⟶ Z, t.iso = g) ↔
      ∀ l, ∃! t : ((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj X ⟶
        ((pullback (f l)).mapLabelled ⋙ Labelled.restrict (a l)).obj Z,
        t.iso = ((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g := by
  let F (l : J) := (pullback (f l)).mapLabelled (I := I) (G := G) ⋙ Labelled.restrict (a l)
  have he (l : J) := Labelled.existsUnique_hom_iff (X := (F l).obj X) (Z := (F l).obj Z)
    (((pullback (f l)).mapMod A ⋙ Mod.comap (a l)).mapIso g)
  rw [Labelled.existsUnique_hom_iff]
  constructor
  · intro h l
    apply (he l).mpr
    intro i n
    change Subobject.mapIsoToOrderIso _
        (Limits.imageSubobject ((pullback (f l)).map (X.step i n).arrow)) =
      Limits.imageSubobject ((pullback (f l)).map (Z.step i n).arrow)
    rw [← pulled_eq_imageSubobject, ← pulled_eq_imageSubobject]
    exact (mapIso_iff_pulled f hf _ _ _).mp (h i n) l
  · intro h i n
    apply (mapIso_iff_pulled f hf _ _ _).mpr
    intro l
    have H := (he l).mp (h l) i n
    change Subobject.mapIsoToOrderIso _
        (Limits.imageSubobject ((pullback (f l)).map (X.step i n).arrow)) =
      Limits.imageSubobject ((pullback (f l)).map (Z.step i n).arrow) at H
    rw [← pulled_eq_imageSubobject, ← pulled_eq_imageSubobject] at H
    exact H

end AlgebraicGeometry.Scheme.Modules.Filtration
