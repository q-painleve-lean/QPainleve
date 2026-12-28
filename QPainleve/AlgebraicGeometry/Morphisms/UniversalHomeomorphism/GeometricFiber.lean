/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
import TauCeti.AlgebraicGeometry.Descent.GeometricFibers

/-! # Detecting universal homeomorphisms on geometric fibres -/

public section

universe u

open CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Universal injectivity amounts to having at most one point in
each geometric fibre. This tests the spaces of the fibre products. -/
theorem universallyInjective_iff_subsingleton_geometric_fiber :
    UniversallyInjective f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      Subsingleton ↥(pullback f g : Scheme.{u}) := by
  constructor
  · intro _ K _ _ g
    have hi : Function.Injective (pullback.snd f g) :=
      UniversallyInjective.universally_injective _ _ _ (IsPullback.of_hasPullback f g).flip
    exact hi.subsingleton
  intro h
  constructor
  intro Y T p g q H
  apply (q.factorsThrough_iff_forall_isAlgClosed_subsingleton_range (𝟙 Y)).mpr
  intro K _ _ t
  have P := (IsPullback.of_hasPullback q t).paste_horiz H.flip
  have : Subsingleton ↥(pullback q t : Scheme.{u}) := by
    have := h _ (t ≫ g)
    exact P.isoPullback.hom.injective.subsingleton
  exact Set.subsingleton_range _

/-- Surjectivity is detected by nonempty geometric fibres, with no
finiteness hypotheses on the morphism. -/
theorem surjective_iff_nonempty_geometric_fiber :
    Surjective f ↔ ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
      Nonempty ↥(pullback f g : Scheme.{u}) := by
  constructor
  · intro _ K _ _ g
    exact (pullback.snd f g).surjective.nonempty
  intro h
  constructor
  intro s
  obtain ⟨y⟩ := h _ (S.fromSpecAlgebraicClosure s)
  refine ⟨pullback.fst f _ y, ?_⟩
  rw [← comp_apply, pullback.condition, comp_apply, Scheme.fromSpecAlgebraicClosure_apply]

/-- A universally closed morphism is a universal homeomorphism precisely
when each geometric fibre consists of a single point. -/
theorem isUniversalHomeomorphism_iff_unique_geometric_fiber [UniversallyClosed f] :
    IsUniversalHomeomorphism f ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        Nonempty (Unique ↥(pullback f g : Scheme.{u})) := by
  rw [isUniversalHomeomorphism_iff_universallyClosed_universallyInjective_surjective,
    f.universallyInjective_iff_subsingleton_geometric_fiber,
    f.surjective_iff_nonempty_geometric_fiber]
  simp only [unique_iff_subsingleton_and_nonempty, forall_and, and_iff_right (inferInstance :
    UniversallyClosed f)]

end AlgebraicGeometry.Scheme.Hom
