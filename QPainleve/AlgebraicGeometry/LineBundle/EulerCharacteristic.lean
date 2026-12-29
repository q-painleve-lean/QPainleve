/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Basic
public import QPainleve.AlgebraicGeometry.Cohomology.ConnectedComponents

/-! # Euler characteristics of lines on connected components -/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [LocallyConnectedSpace C] [Fintype (ConnectedComponents C)]

/-- The truncated Euler characteristic of a line on a proper scheme is the sum
of those of its pullbacks to the connected components. -/
theorem eulerCharBelow_eq_sum_connectedComponents (L : InvertibleSheaf C) (b : ℕ) :
    eulerCharBelow k C L.obj b = ∑ D : ConnectedComponents C,
      eulerCharBelow k _ ((InvertibleSheaf.pullback (Scheme.Opens.ι D.opens)).obj L).obj b := by
  have e (D : ConnectedComponents C) :=
    (restrictFunctorIsoPullback (Scheme.Opens.ι D.opens)).app L.obj
  rw [TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_connectedComponents k L.obj b]
  · exact Finset.sum_congr rfl fun D _ ↦ eulerCharBelow_congr k (e D) _
  · exact fun j _ ↦ finite_cohomology_restrict_connectedComponent k L.obj j

end TauCeti.AlgebraicGeometry.InvertibleSheaf
