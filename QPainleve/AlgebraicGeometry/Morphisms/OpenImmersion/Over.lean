/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.OpenImmersion

/-! # Open immersions on test schemes in an iterated slice -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}} {B : Over S} {A D E : Over B}

/-- In an iterated slice of schemes, factorization through an open immersion is
detected on the underlying topological spaces. -/
theorem IsOpenImmersion.existsUnique_lift_over_over_iff (i : A ⟶ D)
    [IsOpenImmersion i.left.left] (f : E ⟶ D) :
    (∃! l : E ⟶ A, l ≫ i = f) ↔ Set.range f.left.left ⊆ Set.range i.left.left := by
  rw [← IsOpenImmersion.existsUnique_lift_iff_range_subset]
  constructor
  · rintro ⟨l, rfl, -⟩
    exact ⟨l.left.left, rfl, fun _ h ↦ (cancel_mono i.left.left).mp h⟩
  · rintro ⟨g, hg, hu⟩
    have hw : g ≫ A.hom.left = E.hom.left := by
      rw [← Over.w i, ← Over.w f]
      change g ≫ i.left.left ≫ D.hom.left = f.left.left ≫ D.hom.left
      rw [← Category.assoc, hg]
    have hs : g ≫ A.left.hom = E.left.hom := by
      rw [← Over.w A.hom, ← Over.w E.hom, ← Category.assoc, hw]
    refine ⟨Over.homMk (Over.homMk g hs) (Over.OverMorphism.ext hw),
      Over.OverMorphism.ext (Over.OverMorphism.ext hg), ?_⟩
    intro l hl
    exact Over.OverMorphism.ext (Over.OverMorphism.ext
      (hu l.left.left (congrArg (fun a : E ⟶ D ↦ a.left.left) hl)))

/-- A relative test of containment by all maps to an iterated slice
determines an open, since one can test on the open itself. -/
theorem Scheme.Opens.ext_over_over {W Z : D.left.left.Opens}
    (h : ∀ ⦃V : Over B⦄ (f : V ⟶ D),
      Set.range f.left.left ⊆ W ↔ Set.range f.left.left ⊆ Z) : W = Z := by
  have self (U : D.left.left.Opens) : (U ≤ W ↔ U ≤ Z) := by
    let i : Over.mk (U.ι ≫ D.left.hom) ⟶ D.left := Over.homMk U.ι
    have e := h (Over.homMk i (V := D) (U := Over.mk (i ≫ D.hom)) rfl)
    change Set.range U.ι ⊆ W ↔ Set.range U.ι ⊆ Z at e
    rw [U.range_ι] at e
    exact e
  exact le_antisymm ((self W).mp le_rfl) ((self Z).mpr le_rfl)

end AlgebraicGeometry
