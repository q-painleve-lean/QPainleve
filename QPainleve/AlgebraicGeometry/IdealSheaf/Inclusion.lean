/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.Topology.KrullDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

/-! # Projectivity and dimension under inclusion of closed subschemes -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {I J : X.IdealSheafData}

/-- Inclusion of closed subschemes reverses the order on defining ideals. -/
theorem topologicalKrullDim_subscheme_le_of_le (h : I ≤ J) :
    topologicalKrullDim J.subscheme ≤ topologicalKrullDim I.subscheme :=
  (inclusion h).isClosedEmbedding.isInducing.topologicalKrullDim_le

/-- A closed subscheme of a projective closed subscheme is projective
even when the ambient scheme is not projective. -/
theorem isProjectiveOver_subscheme_of_le (R : Type u) [CommRing R] [X.Over (Spec (.of R))]
    [I.subscheme.IsProjectiveOver R] (h : I ≤ J) : J.subscheme.IsProjectiveOver R := by
  have : (inclusion h).IsOver (Spec (.of R)) := by
    constructor
    change inclusion h ≫ I.subschemeι ≫ (X ↘ Spec (.of R)) = J.subschemeι ≫ _
    rw [inclusion_subschemeι_assoc]
  exact IsProjectiveOver.of_isClosedImmersion R (inclusion h)

end AlgebraicGeometry.Scheme.IdealSheafData
