/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.DenseTorus
public import TauCeti.AlgebraicGeometry.Geometrically.Integral

import QPainleve.Algebra.MonoidAlgebra.Reduced
import QPainleve.Geometry.Toric.BaseChange.Fan.Basic
import TauCeti.Algebra.Group.UniqueProds.Submonoid
import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Algebra.Module.Torsion.Hom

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

variable [IsDomain R] [Nonempty Φ.cones]

local notation "B" => (CommRingCat.of (affineChartRing R Φ.lattice (⊥ : PointedCone ℝ V)))

/-- A nonempty toric scheme over a domain is integral. -/
instance isIntegral_finiteFanScheme : IsIntegral (Φ.finiteFanScheme R) := by
  apply (isIntegral_iff_irreducibleSpace_and_isReduced _).2
  refine ⟨(irreducibleSpace_def _).2 ?_, inferInstance⟩
  let j : Spec B ⟶ Φ.finiteFanScheme R := Φ.zeroConeChartι R
  have hd : DenseRange j := j.denseRange
  have hirr := ((IrreducibleSpace.isIrreducible_univ (Spec B)).image j
    j.continuous.continuousOn).closure
  rwa [Set.image_univ, hd.closure_range] at hirr

/-- All geometric fibers of a nonempty fan scheme over a commutative ring are integral. -/
instance geometricallyIntegral_finiteFanSchemeToSpec (A : Type u) [CommRing A] :
    GeometricallyIntegral (Φ.finiteFanSchemeToSpec A) := by
  rw [geometricallyIntegral_iff, geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  exact IsIntegral.of_isIso (Φ.isPullback_finiteFanSchemeMap A K).isoPullback.hom

end TauCeti.Toric.Fan
