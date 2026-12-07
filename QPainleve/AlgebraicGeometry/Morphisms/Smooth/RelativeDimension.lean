/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import Mathlib.Topology.KrullDimension

/-!
# Nontrivial schemes of positive smooth relative dimension

Over a field, a nonempty smooth scheme of positive relative dimension has at least two points.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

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
