/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import QPainleve.CategoryTheory.ObjectProperty.Diagram.Edge
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-! # Cartesian restriction of diagrams of modules -/

public section

open CategoryTheory CategoryTheory.Limits LinearMap

universe u

namespace ModuleCat

variable {R : Type*} [Ring R] {J : Type*} [Category* J] {X Y : J ⥤ ModuleCat.{u} R}
    (i : Y ⟶ X) [Mono i] {a b : J} (e : a ⟶ b)

/-- A subdiagram is cartesian along an arrow precisely when the step at
the source is the inverse image of the step at the target. -/
theorem isPullback_iff_range_eq_comap :
    IsPullback (Y.map e) (i.app a) (i.app b) (X.map e) ↔
      range (i.app a).hom = (range (i.app b).hom).comap (X.map e).hom := by
  constructor
  · intro h
    exact SetLike.coe_injective (Types.range_snd_of_isPullback (h.map (forget (ModuleCat R))))
  · intro h
    apply IsPullback.of_map (forget (ModuleCat R)) (i.naturality e)
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · exact (CommSq.map (forget (ModuleCat R)) ⟨i.naturality e⟩).w
    · exact fun _ _ hxy ↦ (mono_iff_injective (i.app a)).mp inferInstance hxy.2
    · intro y x hy
      have hx : x ∈ range (i.app a).hom := h.ge (show (X.map e).hom x ∈ range (i.app b).hom
        from ⟨y, hy⟩)
      obtain ⟨z, rfl⟩ := hx
      refine ⟨z, (mono_iff_injective (i.app b)).mp inferInstance ?_, rfl⟩
      exact (ConcreteCategory.congr_hom (i.naturality e) z).trans hy.symm

end ModuleCat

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
    (ModuleCat.isPullback_iff_range_eq_comap i (e j)).mpr (h j)

/-- If the comparison functors also reflect the indicated pullbacks,
the inverse image condition characterizes subdiagrams in the comparison locus. -/
theorem commonIsoLocus_edgeComparison_iff_range_eq_comap
    [∀ j, ReflectsLimit (cospan (i.app (b j)) (X.map (e j))) (L j)]
    (hX : commonIsoLocus (edgeComparison e L) X) :
    commonIsoLocus (edgeComparison e L) Y ↔
      ∀ j, range (i.app (a j)).hom = (range (i.app (b j)).hom).comap (X.map (e j)).hom := by
  refine ⟨fun hY j ↦ ?_, commonIsoLocus_edgeComparison_of_range_eq_comap e L i hX⟩
  simp only [commonIsoLocus_iff, edgeComparison_app] at hX hY
  apply (ModuleCat.isPullback_iff_range_eq_comap i (e j)).mp
  apply IsPullback.of_map (L j) (i.naturality (e j))
  exact IsPullback.of_horiz_isIso (CommSq.map (L j) ⟨i.naturality (e j)⟩)
end CategoryTheory.NatTrans
