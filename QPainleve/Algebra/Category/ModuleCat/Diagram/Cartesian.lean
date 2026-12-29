/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Category.ModuleCat.Pullback
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Edge
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! # Cartesian restriction of diagrams of modules -/

public section

open CategoryTheory CategoryTheory.Limits LinearMap

universe u

namespace CategoryTheory.NatTrans

variable {R : Type*} [Ring R] {J I : Type*} [Category* J] {D : I → Type*}
    [∀ j, Category* (D j)] {a b : I → J} (e : ∀ j, a j ⟶ b j)
    (L : ∀ j, ModuleCat.{u} R ⥤ D j) {X Y : J ⥤ ModuleCat.{u} R}
    (i : Y ⟶ X) [Mono i]
    [∀ j, PreservesLimit (cospan (i.app (b j)) (X.map (e j))) (L j)]

/-- A subdiagram inherits the comparison isomorphisms when the source
of each selected edge is the inverse image of its target. -/
theorem commonIsoLocus_edgeComparison_of_range_eq_comap
    (hX : commonIsoLocus (edgeComparison e L) X)
    (h : ∀ j, range (i.app (a j)).hom =
      (range (i.app (b j)).hom).comap (X.map (e j)).hom) :
    commonIsoLocus (edgeComparison e L) Y :=
  commonIsoLocus_edgeComparison_of_isPullback e L i hX fun j ↦
    (CommSq.mk (i.naturality (e j))).isPullback_iff_range_eq_comap.mpr (h j)

/-- If the comparison functors also reflect the indicated pullbacks,
the inverse image condition characterizes subdiagrams in the comparison locus. -/
theorem commonIsoLocus_edgeComparison_iff_range_eq_comap
    [∀ j, ReflectsLimit (cospan (i.app (b j)) (X.map (e j))) (L j)]
    (hX : commonIsoLocus (edgeComparison e L) X) :
    commonIsoLocus (edgeComparison e L) Y ↔
      ∀ j, range (i.app (a j)).hom = (range (i.app (b j)).hom).comap (X.map (e j)).hom := by
  rw [commonIsoLocus_edgeComparison_iff_isPullback e L i hX]
  exact forall_congr' fun j ↦ (CommSq.mk (i.naturality (e j))).isPullback_iff_range_eq_comap

end CategoryTheory.NatTrans
