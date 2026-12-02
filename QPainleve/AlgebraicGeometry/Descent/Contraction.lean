/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Descent.Contraction

/-!
# Descent along a contraction with singleton center

Constancy on the fiber over the center suffices for descent, since the
contraction is an isomorphism over the complement of the center.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- A morphism descends uniquely along a universally closed surjection with singleton center
if the surjection induces isomorphisms on sections and the morphism is constant on the
fiber over the center. -/
theorem existsUnique_comp_eq_of_centre_eq_singleton {X Y Z : Scheme.{u}}
    (c : X ⟶ Y) [UniversallyClosed c] [Surjective c] {q : Y}
    (hc : c.centre = {q}) (hΓ : ∀ U : Y.Opens, IsIso (c.app U)) (h : X ⟶ Z)
    {z : Z} (hq : ∀ ⦃x : X⦄, c x = q → h x = z) :
    ∃! g : Y ⟶ Z, c ≫ g = h := by
  apply c.existsUnique_comp_eq_of_universallyClosed hΓ h
  intro x y heq
  by_cases hx : c x = q
  · exact (hq hx).trans (hq (heq.symm.trans hx)).symm
  · have hmem {w : X} (hw : c w ≠ q) : c w ∈ c.isoLocus := by
      rw [← SetLike.mem_coe, ← c.compl_centre, hc, Set.mem_compl_iff, Set.mem_singleton_iff]
      exact hw
    exact congrArg h (c.injOn_preimage_isoLocus (hmem hx) (hmem (heq ▸ hx)) heq)

end AlgebraicGeometry.Scheme.Hom
