/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Subobject.Diagonal.Interval
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Universal.Intersection

/-! # Base change and fpqc detection for a simultaneous quotient of sheaves

Epimorphy is detected without individual flatness of the covering arrows.
In this range the intersection is preserved as an image on every base change.
To identify the two intersection objects one must also check injectivity.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*} [Finite I]
    (U : I → Subobject M) (g : T ⟶ Y)

local notation "V" g:arg =>
  fun i ↦ imageSubobject (CategoryTheory.Functor.map (pullback g) (Subobject.arrow (U i)))

/-- Recomputing the simultaneous quotient after any base change tests exactly
the epimorphy of the pullback of the original map. -/
theorem epi_pullback_quotientDiagonal_iff :
    Epi ((pullback g).map (quotientDiagonal U)) ↔ Epi (quotientDiagonal (V g)) :=
  (pullback g).epi_map_quotientDiagonal_iff U

/-- An epic diagonal stays epic for all base changes, even when the pulled
subobject inclusions have to be replaced by their images. -/
theorem epi_quotientDiagonal_pulled [Epi (quotientDiagonal U)] :
    Epi (quotientDiagonal (V g)) :=
  (epi_pullback_quotientDiagonal_iff U g).mp (by infer_instance)

/-- All base changes preserve the intersection as an image at a surjective bound. -/
theorem preservesIntersection_of_epi_quotientDiagonal [Epi (quotientDiagonal U)] :
    PreservesIntersection U := by
  rw [preservesIntersection_iff]
  exact fun _ ↦ Functor.imageSubobject_map_iInf_arrow_of_epi (pullback _) U

section Descent

variable {J : Type*} {S : J → Scheme.{u}} (p : ∀ j, S j ⟶ Y)
    (hp : Sieve.ofArrows S p ∈ Scheme.fpqcTopology Y)

include hp

/-- Epimorphy is detected by recomputing the simultaneous quotient on a cover. -/
theorem epi_quotientDiagonal_iff_forall_pulled :
    Epi (quotientDiagonal U) ↔ ∀ j, Epi (quotientDiagonal (V (p j))) := by
  rw [(jointlyFaithful_pullback_of_mem_fpqcTopology p hp).jointlyReflectEpimorphisms.epi_iff]
  exact forall_congr' fun j ↦ epi_pullback_quotientDiagonal_iff U (p j)

/-- The diagonal being epic with kernel a vector bundle of prescribed rank can
be checked on a flat fpqc family. No quasi-coherence of the individual steps
or universal monicity of the kernel is assumed. -/
theorem epi_quotientDiagonal_rank_iff [M.IsQuasicoherent] [∀ j, Flat (p j)] (n : ℕ) :
    (Epi (quotientDiagonal U) ∧ isVectorBundleOfRank Y n (⨅ i, U i : Subobject M)) ↔
      ∀ j, Epi (quotientDiagonal (V (p j))) ∧
        isVectorBundleOfRank (S j) n (⨅ i, (V (p j)) i : Subobject _) := by
  have epi := epi_quotientDiagonal_iff_forall_pulled U p hp
  constructor
  · rintro ⟨he, h⟩ j
    have := isQuasicoherent_of_isFiniteLocallyFree _ (isVectorBundleOfRank_iff.mp h).choose
    exact ⟨epi.mp he j, (isVectorBundleOfRank_iInf_iff U p hp n).mp h j⟩
  · intro h
    obtain ⟨hq, _⟩ := preservesIntersection_of_pulled p hp U
      (fun j ↦ isQuasicoherent_of_isFiniteLocallyFree _
        (isVectorBundleOfRank_iff.mp (h j).2).choose)
      fun j ↦ by
        have := (h j).1
        exact preservesIntersection_of_epi_quotientDiagonal _
    exact ⟨epi.mpr (fun j ↦ (h j).1),
      (isVectorBundleOfRank_iInf_iff U p hp n).mpr fun j ↦ (h j).2⟩

/-- A monotone system of simultaneous quotients has an epic member as soon as
there is one on each member of a finite fpqc covering family. -/
theorem exists_epi_quotientDiagonal_iff [Finite J] {L : Type*} [Preorder L]
    [Nonempty L] [IsDirectedOrder L] (W : L → I → Subobject M) (hW : Monotone W) :
    (∃ l, Epi (quotientDiagonal (W l))) ↔
      ∀ j, ∃ l, Epi (quotientDiagonal fun i ↦
        imageSubobject ((pullback (p j)).map (W l i).arrow)) := by
  constructor
  · rintro ⟨l, he⟩ j
    exact ⟨l, epi_quotientDiagonal_pulled (W l) (p j)⟩
  · intro h
    choose l hl using h
    obtain ⟨b, hb⟩ := Set.finite_range l |>.bddAbove
    refine ⟨b, (epi_quotientDiagonal_iff_forall_pulled (W b) p hp).mpr fun j ↦ ?_⟩
    have := hl j
    refine epi_quotientDiagonal_of_le (U := fun i ↦
      imageSubobject ((pullback (p j)).map (W (l j) i).arrow)) ?_
    exact fun i ↦ (pullback (p j)).monotone_imageSubobject_map_arrow M
      (hW (hb (Set.mem_range_self j)) i)

end Descent

end AlgebraicGeometry.Scheme.Modules
