/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Fan

import QPainleve.Geometry.Toric.Algebraic.BaseChange.FunctionField
import QPainleve.Geometry.Toric.Algebraic.BaseChange.RegularChart
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Krull dimension of toric fan schemes

Over a field, a nonempty fan scheme has the dimension of its open torus chart.
-/

public section

open AlgebraicGeometry CategoryTheory Module
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- Over a field, the Krull dimension of a nonempty fan scheme equals the lattice rank. -/
theorem topologicalKrullDim_finiteFanScheme (Φ : Fan i) (k : Type u) [Field k]
    [Nonempty Φ.cones] :
    topologicalKrullDim (Φ.finiteFanScheme k) = finrank ℤ N := by
  let f := Φ.finiteFanSchemeToSpec k
  let hbot := Φ.bot_mem (inferInstance : Nonempty Φ.cones).some.property
  let j := Φ.affineChartι k ⟨⊥, hbot⟩
  have hdim : SmoothOfRelativeDimension (finrank ℤ N) (j ≫ f) := by
    change SmoothOfRelativeDimension _ (Φ.affineChartι k ⟨⊥, hbot⟩ ≫ Φ.finiteFanSchemeToSpec k)
    rw [Φ.affineChartι_finiteFanSchemeToSpec k ⟨⊥, hbot⟩]
    exact (isRegularCone_bot Φ.lattice).smoothOfRelativeDimension_affineChart (R := k) Φ.lattice
  rw [← topologicalKrullDim_eq_of_isOpenEmbedding_of_locallyOfFiniteType f j.isOpenEmbedding]
  exact topologicalKrullDim_eq_of_smoothOfRelativeDimension (j ≫ f)

end TauCeti.Toric.Fan
