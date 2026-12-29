/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FittingIdeal.Stalk
public import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Basic
import TauCeti.AlgebraicGeometry.Modules.Differentials.Stalk

/-!
# The stalk ideal of the singular subscheme

For a syntomic relative curve over an affine base, the ideal of the singular
subscheme at a point is the first Fitting ideal of the Kähler differentials
of the local ring.
-/

public section

open KaehlerDifferential
open TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

/-- The first Fitting ideal of the differentials of a syntomic curve's local ring
is the stalk ideal of its singular subscheme. -/
theorem singularLocus_stalkIdeal_eq_fittingIdeal
    {k : Type u} [CommRing k] {C : Scheme.{u}} [C.Over (Spec (.of k))]
    [SyntomicOfRelativeDimension 1 (C ↘ Spec (.of k))] (p : C) :
    letI := TauCeti.AlgebraicGeometry.essFiniteType_stalk k C p
    (C.singularLocus k).stalkIdeal p =
      fittingIdeal (C.presheaf.stalk p) Ω[C.presheaf.stalk p⁄k] 1 := by
  rw [Scheme.singularLocus_def, Modules.stalkIdeal_fittingIdeal]
  exact TauCeti.fittingIdeal_congr (C.relativeDifferentialsStalkEquiv k p) 1

end AlgebraicGeometry.Scheme
