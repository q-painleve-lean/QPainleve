/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ConnectedComponents.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation

/-! # Finite cohomology on connected components of a proper scheme -/

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Modules

/-- A finitely presented module on a proper scheme over a Noetherian ring has
finite cohomology on each connected component. -/
theorem finite_cohomology_restrict_connectedComponent (R : Type u) [CommRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} [C.Over (Spec (.of R))] [IsProper (C ↘ Spec (.of R))]
    [LocallyConnectedSpace C]
    (M : C.Modules) [M.IsFinitePresentation] (j : ℕ) (D : ConnectedComponents C) :
    Module.Finite R (Cohomology ((restrictFunctor (Scheme.Opens.ι D.opens)).obj M) j) := by
  have : IsProper ((Scheme.Opens.toScheme D.opens) ↘ Spec (.of R)) :=
    inferInstanceAs (IsProper (Scheme.Opens.ι D.opens ≫ (C ↘ Spec (.of R))))
  exact finite_cohomology_of_isProper R (M.restrict (Scheme.Opens.ι D.opens)) j

variable (k : Type u) [Field k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
  [IsProper (C ↘ Spec (.of k))] [LocallyConnectedSpace C] [Fintype (ConnectedComponents C)]

/-- The truncated Euler characteristic of a finitely presented module on a proper scheme is the sum
of those of its pullbacks to the connected components. -/
theorem eulerCharBelow_eq_sum_pullback_connectedComponents
    (M : C.Modules) [M.IsFinitePresentation] (b : ℕ) :
    eulerCharBelow k C M b = ∑ D : ConnectedComponents C,
      eulerCharBelow k _ ((pullback (Scheme.Opens.ι D.opens)).obj M) b := by
  have e (D : ConnectedComponents C) :=
    (restrictFunctorIsoPullback (Scheme.Opens.ι D.opens)).app M
  rw [TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_connectedComponents k M b]
  · exact Finset.sum_congr rfl fun D _ ↦ eulerCharBelow_congr k (e D) _
  · exact fun j _ ↦ finite_cohomology_restrict_connectedComponent k M j

end AlgebraicGeometry.Scheme.Modules
