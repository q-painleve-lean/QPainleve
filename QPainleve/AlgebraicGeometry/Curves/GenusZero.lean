/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.Curves.Genus.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Normalization

import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections

/-!
# Integral proper curves of arithmetic genus zero

Over an algebraically closed field, the normalization comparison for the arithmetic
genus forces a proper integral curve of genus zero to be regular. A rational point
then gives an isomorphism to the projective line over the field. This connects the
normalization formula with Tau Ceti's genus-zero classification for regular curves.
See [Stacks Project, Section 53.10](https://stacks.math.columbia.edu/tag/0C6L).
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}}
  [C.Over (Spec (.of k))] [C.IsCurveOver k]

/-- Over an algebraically closed field, a proper integral curve has arithmetic genus zero
exactly when it is isomorphic to the projective line over the field. -/
theorem genus_eq_zero_iff_exists_iso_projectiveLine :
    C.genus k = 0 ↔ ∃ e : C ≅ projectiveLine k, e.hom.IsOver (Spec (.of k)) := by
  rw [Scheme.genus_def, Scheme.finrank_cohomology_one_trivial_eq_zero_iff_exists_iso_projectiveLine]

end AlgebraicGeometry.Scheme
