/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.Algebraic.BaseChange.DenseTorus
public import TauCeti.AlgebraicGeometry.Geometrically.Integral

import QPainleve.Algebra.MonoidAlgebra.Reduced
import QPainleve.Geometry.Toric.Algebraic.BaseChange.Fan.Basic
import TauCeti.Algebra.Group.UniqueProds.Submonoid
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Torsion.Hom
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

/-!
# Integrality of toric fan schemes

The dense torus and the affine cone charts yield integral geometric fibers over every base ring.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace TauCeti.Toric.Fan

universe u

variable (R : Type u) [CommRing R]
  {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (Φ : Fan i)

/-- A toric fan scheme over a reduced ring is reduced. -/
instance isReduced_finiteFanScheme [_root_.IsReduced R] : IsReduced (Φ.finiteFanScheme R) := by
  refine @IsReduced.of_openCover _ (Φ.affineChartOpenCover R) ?_
  intro σ
  let cone : Φ.cones := σ
  rw [Φ.affineChartOpenCover_X R cone]
  change IsReduced (Spec (.of (affineChartRing R Φ.lattice cone.val)))
  infer_instance

end TauCeti.Toric.Fan
