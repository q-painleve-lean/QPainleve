/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-!
# Smooth schemes over a field and bounds on their local dimensions

Over a field, a nonempty smooth scheme of positive relative dimension has at least two points.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

/-- Over a field, smoothness and an upper bound on relative dimension give
regular local rings of bounded dimension at every point, including nonclosed points. -/
theorem isRegularLocalRing_stalk_and_ringKrullDim_le {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (d : ℕ) [Smooth f] [RelativeDimensionLE d f] (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ d := by
  refine ⟨isRegularLocalRing_stalk_of_smooth f x, ?_⟩
  rw [ringKrullDim_stalk_eq_coheight]
  exact_mod_cast coheight_le_of_relativeDimensionLE_of_field (d := d) f x

/-- A nonempty scheme smooth of positive relative dimension over a field has at least two points. -/
theorem nontrivial_of_smoothOfRelativeDimension {k : Type u} [Field k] {X : Scheme.{u}}
    [Nonempty X] (f : X ⟶ Spec (.of k)) {n : ℕ} [SmoothOfRelativeDimension n f]
    (hn : n ≠ 0) : Nontrivial X := by
  rw [← not_subsingleton_iff_nontrivial]
  intro h
  have : DiscreteTopology X := Subsingleton.discreteTopology
  have hdim := topologicalKrullDim_zero_of_discreteTopology X
  rw [topologicalKrullDim_eq_of_smoothOfRelativeDimension f (n := n)] at hdim
  exact hn (Nat.le_zero.mp (by exact_mod_cast hdim))

end AlgebraicGeometry.Scheme.Hom
