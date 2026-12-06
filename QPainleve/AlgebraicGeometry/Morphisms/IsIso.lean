/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Basic

/-!
# Detecting isomorphisms on an open cover

A pullback square on each target chart can be used to check that a scheme morphism
is an isomorphism.
-/

public section

universe u v

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.OpenCover

/-- A morphism is an isomorphism if its base change to each member of an open cover
is presented by a pullback square whose map to the chart is an isomorphism. -/
theorem isIso_of_isPullback {X Y : Scheme.{u}} (𝒰 : Y.OpenCover.{v}) {f : X ⟶ Y}
    (h : ∀ i, ∃ (W : Scheme.{u}) (a : W ⟶ X) (b : W ⟶ 𝒰.X i),
      IsPullback a b f (𝒰.f i) ∧ IsIso b) : IsIso f := by
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme) 𝒰
    fun i ↦ ?_
  obtain ⟨W, a, b, sq, hb⟩ := h i
  change IsIso (pullback.snd f (𝒰.f i))
  rw [← sq.isoPullback_inv_snd]
  infer_instance

end AlgebraicGeometry.Scheme.OpenCover
