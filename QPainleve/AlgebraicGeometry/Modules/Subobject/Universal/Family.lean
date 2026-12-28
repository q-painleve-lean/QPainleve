/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Subobject.Descent
import QPainleve.CategoryTheory.Subobject.Image
import QPainleve.CategoryTheory.Sites.UniversalTest

/-!
# Detecting universal intersections and exhaustion on a cover

The candidate for an intersection is part of the test. This avoids
requiring any of the functors to preserve arbitrary meets.
-/

public noncomputable section

open CategoryTheory
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

local notation "img(" f ", " U ")" =>
  imageSubobject (CategoryTheory.Functor.map (pullback f) (Subobject.arrow U))

variable {Y : Scheme.{u}} {J : Type*} {T : J → Scheme.{u}}
    (f : ∀ j, T j ⟶ Y) (hf : Sieve.ofArrows T f ∈ Scheme.fpqcTopology Y)
    {M : Y.Modules} {I : Type*} (U : I → Subobject M)

include hf

/-- A specified subobject is the intersection if its images are the
intersections of the corresponding images on the covering family. -/
theorem eq_iInf_of_pulled_eq_iInf (V : Subobject M)
    (h : ∀ j, img(f j, V) = ⨅ i, img(f j, U i)) : V = ⨅ i, U i := by
  apply le_antisymm
  · exact le_iInf fun i ↦ le_of_pulled_le f hf fun j ↦
      (h j).le.trans (iInf_le _ i)
  · apply le_of_pulled_le f hf
    intro j
    rw [h]
    exact ((pullback (f j)).monotone_imageSubobject_map_arrow M).map_iInf_le

local notation "π₁" g:arg j:arg => Limits.pullback.fst g (f j)

/-- An arbitrary family is exhaustive after every base change exactly when
its images on a cover have this property. -/
theorem forall_iSup_pullback_eq_top_iff :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨆ i, img(g, U i)) = ⊤) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), (⨆ i, img(b, img(f j, U i))) = ⊤ := by
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ (⨆ i, img(g, U i)) = ⊤) ?_).trans ?_
  · intro S g hc h
    apply iSup_eq_top_of_pulled_eq_top _ hc
    intro j
    apply (Subobject.mapIsoToOrderIso ((pullbackComp (π₁ g j) g).app M)).injective
    simp only [OrderIso.map_iSup, OrderIso.map_top, Functor.imageSubobject_map_comp_of_iso]
    exact h j
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    rw [← (Subobject.mapIsoToOrderIso ((pullbackComp b (f j)).app M)).injective.eq_iff
      (a := ⨆ i, img(b, img(f j, U i)))]
    simp only [OrderIso.map_iSup, OrderIso.map_top, Functor.imageSubobject_map_comp_of_iso]

/-- An arbitrary family is separated after every base change exactly when
its images on a cover have this property. -/
theorem forall_iInf_pullback_eq_bot_iff :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), (⨅ i, img(g, U i)) = ⊥) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j), (⨅ i, img(b, img(f j, U i))) = ⊥ := by
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ (⨅ i, img(g, U i)) = ⊥) ?_).trans ?_
  · intro S g hc h
    apply iInf_eq_bot_of_pulled_eq_bot _ hc
    intro j
    apply (Subobject.mapIsoToOrderIso ((pullbackComp (π₁ g j) g).app M)).injective
    simp only [OrderIso.map_iInf, OrderIso.map_bot, Functor.imageSubobject_map_comp_of_iso]
    exact h j
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    rw [← (Subobject.mapIsoToOrderIso ((pullbackComp b (f j)).app M)).injective.eq_iff
      (a := ⨅ i, img(b, img(f j, U i)))]
    simp only [OrderIso.map_iInf, OrderIso.map_bot, Functor.imageSubobject_map_comp_of_iso]

/-- A specified subobject computes the intersection after every base change if
and only if it does so on each member of the cover. No flatness assumption
is needed here, even for an infinite family. -/
theorem forall_pullback_eq_iInf_iff (V : Subobject M) :
    (∀ {S : Scheme.{u}} (g : S ⟶ Y), img(g, V) = ⨅ i, img(g, U i)) ↔
      ∀ j {Z : Scheme.{u}} (b : Z ⟶ T j),
        img(b, img(f j, V)) = ⨅ i, img(b, img(f j, U i)) := by
  refine (Scheme.fpqcTopology.forall_iff_forall_comp_of_local f hf
    (fun g ↦ img(g, V) = ⨅ i, img(g, U i)) ?_).trans ?_
  · intro S g hc h
    apply eq_iInf_of_pulled_eq_iInf _ hc
    intro j
    apply (Subobject.mapIsoToOrderIso ((pullbackComp (π₁ g j) g).app M)).injective
    simp only [OrderIso.map_iInf, Functor.imageSubobject_map_comp_of_iso]
    exact h j
  · refine forall_congr' fun j ↦ forall_congr' fun Z ↦ forall_congr' fun b ↦ ?_
    rw [← (Subobject.mapIsoToOrderIso ((pullbackComp b (f j)).app M)).injective.eq_iff
      (a := img(b, img(f j, V)))]
    simp only [OrderIso.map_iInf, Functor.imageSubobject_map_comp_of_iso]

end AlgebraicGeometry.Scheme.Modules
