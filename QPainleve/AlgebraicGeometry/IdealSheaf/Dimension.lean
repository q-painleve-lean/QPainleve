/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.Product
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.Topology.KrullDimension.ClosedCover

/-! # Dimension and equality tests for closed subschemes -/

public section

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme}

/-- An inclusion between integral curves of dimension one is an equality. -/
theorem eq_of_le_of_integral_curves {I J : X.IdealSheafData}
    [IsIntegral I.subscheme] [IsIntegral J.subscheme]
    (hI : topologicalKrullDim I.subscheme ≤ 1) (hJ : topologicalKrullDim J.subscheme = 1)
    (h : I ≤ J) : I = J := by
  have : Nontrivial J.subscheme := TauCeti.nontrivial_of_topologicalKrullDim_pos
    (by rw [hJ]; decide)
  have := TauCeti.AlgebraicGeometry.Scheme.surjective_of_isClosedImmersion hI (inclusion h)
  have := isIso_of_isClosedImmersion_of_surjective (inclusion h)
  simpa only [inclusion_subschemeι, ker_subschemeι] using
    (Scheme.Hom.ker_comp_of_isIso (inclusion h) I.subschemeι).symm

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
