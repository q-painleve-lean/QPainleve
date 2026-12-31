/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan

import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Algebra.Group.UniqueProds.Submonoid
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Torsion.Hom

/-!
# Finite type and Noetherianity of toric schemes

Gordan's lemma gives finite algebra generation for the coordinate ring of each chart.
-/

public section

open Algebra

namespace TauCeti.Toric

variable (R : Type*) [CommRing R] {N V : Type*} [AddCommGroup N] [AddCommGroup V]
  [Module ℝ V] {i : N →+ V} {σ : PointedCone ℝ V}

/-- The coordinate ring of a toric chart over a domain is a domain. -/
instance isDomain_affineChartRing [IsDomain R] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) : IsDomain (affineChartRing R hi σ) :=
  inferInstanceAs (IsDomain (AddMonoidAlgebra R (dualSemigroup hi σ)))

/-- The monomials of a finite generating set of the dual semigroup generate the chart algebra. -/
theorem IsToricCone.finiteType_affineChartRing (hσ : IsToricCone i σ)
    (hi : IsIntegralLattice i) : FiniteType R (affineChartRing R hi σ) := by
  have : AddMonoid.FG (dualSemigroup hi σ) := hσ.fg_dualSemigroup hi
  infer_instance

/-- Over a Noetherian coefficient ring, the coordinate ring of a toric cone is Noetherian. -/
theorem IsToricCone.isNoetherianRing_affineChartRing [IsNoetherianRing R]
    (hσ : IsToricCone i σ) (hi : IsIntegralLattice i) : IsNoetherianRing (affineChartRing R hi σ) :=
  have := hσ.finiteType_affineChartRing R hi
  FiniteType.isNoetherianRing R _

end TauCeti.Toric
