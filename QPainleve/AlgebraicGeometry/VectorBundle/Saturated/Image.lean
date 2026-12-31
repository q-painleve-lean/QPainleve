/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Saturated.Quotient
public import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Map
import TauCeti.AlgebraicGeometry.VectorBundle.Saturated.Degree

/-! # A degree bound for arbitrary maps of vector bundles on a normal curve -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Module
open scoped AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf

open _root_.AlgebraicGeometry

universe u

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
    (hX : topologicalKrullDim X ≤ 1) {E F : FiniteLocallyFreeSheaf X}

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]

/-- The saturation of the image of a bundle map has degree at least the
degree of the source minus the degree of the saturated generic kernel.
The sheaf image need not be a subbundle of the target. -/
theorem degree_sub_degree_saturatedSubbundle_ker_le_degree_saturatedSubbundle_range
    (f : E ⟶ F) :
    degree k E -
        degree k (E.saturatedSubbundle (LinearMap.ker ((genericFiber X).map f).hom.hom) hX) ≤
      degree k (F.saturatedSubbundle (LinearMap.range ((genericFiber X).map f).hom.hom) hX) := by
  let g := quotientSaturatedSubbundleDesc hX f le_rfl
  have : Mono g.hom := (mono_quotientSaturatedSubbundleDesc_iff hX f le_rfl).mpr rfl
  have h := degree_saturatedSubbundle_le_degree_saturatedSubbundle_map hX g (W := ⊤) k
  rw [degree_saturatedSubbundle_top, degree_quotientSaturatedSubbundle, Submodule.map_top,
    range_genericFiber_map_quotientSaturatedSubbundleDesc] at h
  exact h

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf
