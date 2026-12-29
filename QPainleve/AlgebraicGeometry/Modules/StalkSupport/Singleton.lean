/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.UniversalHomeomorphism.GeometricFiber
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Basic
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-! # Universal homeomorphisms from singleton fibre supports -/

public noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X S Z T : Scheme.{u}} (M : X.Modules) [M.IsQuasicoherent] [M.IsFiniteType]
    (f : X ⟶ S)

/-- A universally injective model with image the stalk support is
one-pointed after base change if and only if the pulled back module is.
No comparison of the defining ideals under base change is needed. -/
theorem unique_pullback_iff (i : Z ⟶ X) [UniversallyInjective i]
    (hi : Set.range i = M.stalkSupport) (g : T ⟶ S) :
    Nonempty (Unique ↥(Limits.pullback (i ≫ f) g : Scheme.{u})) ↔
      ∃ x, ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport = {x} := by
  let p := Limits.pullback.fst f g
  let j := Limits.pullback.snd i p
  have H := IsPullback.of_hasPullback i p
  have h := H.paste_vert (IsPullback.of_hasPullback f g)
  have hj : Function.Injective j := UniversallyInjective.universally_injective _ _ _ H.flip
  let e := h.isoPullback.inv.homeomorph.toEquiv.trans (Equiv.ofInjective j hj)
  have he : Set.range j = ((pullback p).obj M).stalkSupport := by
    rw [stalkSupport_pullback, ← hi]
    exact Scheme.Pullback.range_snd_of_isPullback H
  rw [← he, Set.exists_eq_singleton_iff_nonempty_subsingleton, unique_iff_subsingleton_and_nonempty,
    e.nonempty_congr, e.subsingleton_congr, Set.nonempty_coe_sort, Set.subsingleton_coe, and_comm]

/-- For a universally closed support, being a universal homeomorphism
over the base amounts to having singleton support on every geometric
fibre. Nilpotent structure may remain on the support. -/
theorem isUniversalHomeomorphism_iff_singleton_stalkSupport
    (i : Z ⟶ X) [UniversallyInjective i] [UniversallyClosed (i ≫ f)]
    (hi : Set.range i = M.stalkSupport) :
    IsUniversalHomeomorphism (i ≫ f) ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (g : Spec (.of K) ⟶ S),
        ∃ x, ((pullback (Limits.pullback.fst f g)).obj M).stalkSupport = {x} := by
  rw [Hom.isUniversalHomeomorphism_iff_unique_geometric_fiber]
  exact forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun g ↦ M.unique_pullback_iff f i hi g

end AlgebraicGeometry.Scheme.Modules
