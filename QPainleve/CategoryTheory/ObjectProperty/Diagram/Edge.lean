/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.NatTrans.IsoLocus
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! # Comparison maps along selected edges of a diagram -/

public section

open CategoryTheory Limits

namespace CategoryTheory.NatTrans

variable {J A I : Type*} [Category* J] [Category* A]
  {D : I → Type*} [∀ i, Category* (D i)]
  {a b : I → J} (e : ∀ i, a i ⟶ b i) (L : ∀ i, A ⥤ D i)

/-- The comparison at an edge is its image under the corresponding functor. -/
def edgeComparison (i : I) :
    (evaluation J A).obj (a i) ⋙ L i ⟶ (evaluation J A).obj (b i) ⋙ L i :=
  Functor.whiskerRight ((evaluation J A).map (e i)) (L i)

@[simp]
theorem edgeComparison_app (i : I) (X : J ⥤ A) :
    (edgeComparison e L i).app X = (L i).map (X.map (e i)) := by
  rfl

/-- A subdiagram cartesian along the specified edges still satisfies the
comparison conditions if the functors preserve these pullbacks. -/
theorem commonIsoLocus_edgeComparison_of_isPullback
    {X Y : J ⥤ A} (f : Y ⟶ X)
    [∀ i, PreservesLimit (cospan (f.app (b i)) (X.map (e i))) (L i)]
    (hX : commonIsoLocus (edgeComparison e L) X)
    (h : ∀ i, IsPullback (Y.map (e i)) (f.app (a i)) (f.app (b i)) (X.map (e i))) :
    commonIsoLocus (edgeComparison e L) Y := by
  simp only [commonIsoLocus_iff, edgeComparison_app] at hX ⊢
  exact fun i ↦ ((h i).map (L i)).isIso_fst_of_isIso (hX i)

/-- If the comparison functors also reflect these pullbacks, the comparison
isomorphisms on the source characterize cartesianness along the selected edges. -/
theorem commonIsoLocus_edgeComparison_iff_isPullback
    {X Y : J ⥤ A} (f : Y ⟶ X)
    [∀ i, PreservesLimit (cospan (f.app (b i)) (X.map (e i))) (L i)]
    [∀ i, ReflectsLimit (cospan (f.app (b i)) (X.map (e i))) (L i)]
    (hX : commonIsoLocus (edgeComparison e L) X) :
    commonIsoLocus (edgeComparison e L) Y ↔
      ∀ i, IsPullback (Y.map (e i)) (f.app (a i)) (f.app (b i)) (X.map (e i)) := by
  refine ⟨fun hY i ↦ ?_, commonIsoLocus_edgeComparison_of_isPullback e L f hX⟩
  simp only [commonIsoLocus_iff, edgeComparison_app] at hX hY
  apply IsPullback.of_map (L i) (f.naturality (e i))
  exact IsPullback.of_horiz_isIso (CommSq.map (L i) ⟨f.naturality (e i)⟩)

end CategoryTheory.NatTrans
