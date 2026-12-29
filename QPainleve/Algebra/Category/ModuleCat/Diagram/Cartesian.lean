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

namespace CategoryTheory.CommSq

/-- A commutative square of modules with monic vertical maps is a pullback
precisely when the left range is the inverse image of the right range. -/
theorem isPullback_iff_range_eq_comap {R : Type*} [Ring R] {A B C D : ModuleCat.{u} R}
    {f : A ⟶ B} {l : A ⟶ C} {r : B ⟶ D} {g : C ⟶ D} (sq : CommSq f l r g)
    [Mono l] [Mono r] :
    IsPullback f l r g ↔ range l.hom = (range r.hom).comap g.hom := by
  constructor
  · intro h
    exact SetLike.coe_injective (Types.range_snd_of_isPullback (h.map (forget (ModuleCat R))))
  · intro h
    apply IsPullback.of_map (forget (ModuleCat R)) sq.w
    refine (Types.isPullback_iff _ _ _ _).mpr ⟨?_, ?_, ?_⟩
    · exact (CommSq.map (forget (ModuleCat R)) sq).w
    · exact fun _ _ hxy ↦ (ModuleCat.mono_iff_injective l).mp inferInstance hxy.2
    · intro y x hy
      have hx : x ∈ range l.hom := h.ge (show g.hom x ∈ range r.hom
        from ⟨y, hy⟩)
      obtain ⟨z, rfl⟩ := hx
      refine ⟨z, (ModuleCat.mono_iff_injective r).mp inferInstance ?_, rfl⟩
      exact (ConcreteCategory.congr_hom sq.w z).trans hy.symm

end CategoryTheory.CommSq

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
  refine ⟨fun hY j ↦ ?_, commonIsoLocus_edgeComparison_of_range_eq_comap e L i hX⟩
  simp only [commonIsoLocus_iff, edgeComparison_app] at hX hY
  apply (CommSq.mk (i.naturality (e j))).isPullback_iff_range_eq_comap.mp
  apply IsPullback.of_map (L j) (i.naturality (e j))
  exact IsPullback.of_horiz_isIso (CommSq.map (L j) ⟨i.naturality (e j)⟩)
end CategoryTheory.NatTrans
