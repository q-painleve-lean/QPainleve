/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.Exact
public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import QPainleve.AlgebraicGeometry.VectorBundle.Product

/-! # Rank from the sizes of a linear presentation -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {I J : Type} [Finite I] [Finite J]
    {B : Matrix J I (Fin 2 → R)}

/-- In a linear presentation of a vector bundle the number of generators
is the sum of the number of relations and the rank at any point. -/
theorem HasLinearPresentation.card_eq_add_rank
    {E : FiniteLocallyFreeSheaf (projectiveLine R)} (h : HasLinearPresentation R E.obj B)
    (x : projectiveLine R) : Nat.card J = Nat.card I + E.rank x := by
  obtain ⟨g, w, hs⟩ := (hasLinearPresentation_iff R B).mp h
  obtain ⟨ha, ha'⟩ := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_biproduct_invertible I (twistingLineBundleOne R).dual)
  obtain ⟨hb, hb'⟩ := isVectorBundleOfRank_iff.mp
    (isVectorBundleOfRank_biproduct_invertible J (𝟙_ (InvertibleSheaf (projectiveLine R))))
  rw [← (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp ha' x,
    ← (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp hb' x]
  exact FiniteLocallyFreeSheaf.rank_apply_of_shortExact
    (E := ⟨_, ha⟩) (F := ⟨_, hb⟩) (G := E) hs x

/-- A linear presentation forces the rank of the presented bundle to
be constant. The conclusion also applies over the zero ring. -/
theorem HasLinearPresentation.isVectorBundleOfRank
    {M : (projectiveLine R).Modules} (h : HasLinearPresentation R M B)
    (hM : isFiniteLocallyFree (projectiveLine R) M) :
    isVectorBundleOfRank (projectiveLine R) (Nat.card J - Nat.card I) M := by
  refine isVectorBundleOfRank_iff.mpr ⟨hM,
    (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x ↦ ?_⟩
  rw [h.card_eq_add_rank (E := ⟨M, hM⟩) x, Nat.add_sub_cancel_left]

end TauCeti.AlgebraicGeometry.projectiveLine
