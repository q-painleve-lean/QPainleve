/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.ClosedImmersion.Fiber
public import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import QPainleve.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.GeometricFiber

/-! # Proper morphisms with trivial geometric fibres -/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f]

/-- Every geometric fibre is isomorphic to its base point precisely
when the proper morphism is a surjective closed immersion. -/
theorem isThickening_iff_geometric :
    IsThickening f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      IsIso (pullback.snd f g) := by
  refine ⟨fun _ _ _ _ g ↦ isIso_of_isClosedImmersion_of_surjective _, fun h ↦ ?_⟩
  rw [isThickening_iff, f.isClosedImmersion_iff_geometric,
    f.surjective_iff_nonempty_geometric_fiber]
  constructor
  · intro K _ _ g
    have := h K g
    infer_instance
  · intro K _ _ g
    have := h K g
    exact (pullback.snd f g).surjective.nonempty

end AlgebraicGeometry.Scheme.Hom
