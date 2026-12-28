/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.UniversalHomeomorphism
public import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Pullback.Carrier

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
  intro Y T p g q H y y' e
  let t := T.fromSpecAlgebraicClosure (q y)
  have he : Set.range t = {q y} := T.range_fromSpecAlgebraicClosure _
  have P := (IsPullback.of_hasPullback q t).paste_horiz H.flip
  have : Subsingleton ↥(pullback q t : Scheme.{u}) := by
    have := h _ (t ≫ g)
    exact P.isoPullback.hom.injective.subsingleton
  have hs : (q ⁻¹' {q y}).Subsingleton := by
    rw [← he, ← Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback q t)]
    exact Set.subsingleton_range _
  exact hs (show y ∈ q ⁻¹' {q y} from rfl) (show y' ∈ q ⁻¹' {q y} from e.symm)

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
