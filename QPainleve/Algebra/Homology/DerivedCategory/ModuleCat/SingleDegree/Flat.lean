/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.HomologyRank
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.SingleDegree.Equivalence
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FlatInDegree.Basic

/-! # Flatness and rank from the perfect single-degree condition -/

public section

open CategoryTheory

namespace DerivedCategory

universe u w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
    {d : ℤ} {r : ℕ} {X : DerivedCategory (ModuleCat.{u} R)}

/-- A perfect object with constant fibre ranks in just one degree
is flat in that degree and has a finite projective cohomology module
of the given rank. Conversely these conditions suffice. -/
theorem singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank :
    singleDegreeProperty R d r X ↔ flatInDegree R d X ∧
      homologyFiniteProjectiveOfRank R d r X := by
  rw [homologyFiniteProjectiveOfRank_iff, singleDegreeProperty_iff_homology, flatInDegree.iff,
    TauCeti.CommAlgCat.finiteProjectiveOfRank_prop_iff]
  constructor
  · rintro ⟨hz, ⟨hf, hp⟩, hr⟩
    exact ⟨⟨hz, inferInstance⟩, hf, hp, hr⟩
  · exact fun ⟨⟨hz, _⟩, hf, hp, hr⟩ ↦ ⟨hz, ⟨hf, hp⟩, hr⟩

/-- A single-degree cofiber supplies both the flatness and the rank conditions. -/
theorem singleDegreeProperty.trW_flatInDegree_and_homologyFiniteProjectiveOfRank
    {Y : DerivedCategory (ModuleCat.{u} R)} {f : X ⟶ Y} (h : (singleDegreeProperty R d r).trW f) :
    (flatInDegree R d).trW f ∧ (homologyFiniteProjectiveOfRank R d r).trW f := by
  obtain ⟨Z, g, δ, hT, hZ⟩ := h
  obtain ⟨hf, hr⟩ := singleDegreeProperty_iff_flatInDegree_and_homologyFiniteProjectiveOfRank.mp hZ
  exact ⟨⟨Z, g, δ, hT, hf⟩, ⟨Z, g, δ, hT, hr⟩⟩

end DerivedCategory
