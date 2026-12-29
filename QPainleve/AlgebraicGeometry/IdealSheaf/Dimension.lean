/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.Topology.KrullDimension.ClosedCover

/-! # Dimension of a union of closed subschemes -/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme}

/-- Dimension of the scheme-theoretic union of two closed subschemes. -/
@[simp] theorem topologicalKrullDim_subscheme_inf (I J : X.IdealSheafData) :
    topologicalKrullDim (I ⊓ J).subscheme =
      topologicalKrullDim I.subscheme ⊔ topologicalKrullDim J.subscheme := by
  have H (K : X.IdealSheafData) :
      topologicalKrullDim K.subscheme = topologicalKrullDim (closure (K.support : Set X)) := by
    rw [K.support.isClosed.closure_eq, ← K.range_subschemeι]
    exact K.subschemeι.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph
      |>.topologicalKrullDim_eq
  rw [H, H I, H J, support_inf, TopologicalSpace.Closeds.coe_sup, Set.union_eq_iUnion,
    TauCeti.topologicalKrullDim_closure_iUnion_of_finite, iSup_bool_eq]
  rfl

end AlgebraicGeometry.Scheme.IdealSheafData
