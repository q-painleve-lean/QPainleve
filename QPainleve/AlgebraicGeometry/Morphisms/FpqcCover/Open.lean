/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.Restrict
public import TauCeti.AlgebraicGeometry.Morphisms.FpqcCover

/-! # Fpqc charts of flat open morphisms -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

variable {T S : Scheme.{u}} {g : T ⟶ S} {V : T.Opens} {U : S.Opens}

/-- Openness of the given map already suffices for the covering condition. -/
theorem TauCeti.AlgebraicGeometry.IsFpqcCover.of_isOpenMap
    [Surjective g] [Flat g] (hg : IsOpenMap g) : IsFpqcCover g :=
  ⟨inferInstance, inferInstance, .of_isOpenMap (𝒰 := g.cover (P := ⊤) trivial) fun _ ↦ hg⟩

namespace AlgebraicGeometry.Scheme.Hom

variable (g)

/-- Any open chart maps by an fpqc cover to its image. -/
theorem isFpqcCover_resLE_of_image_eq [Flat g] (hg : IsOpenMap g)
    (e : V ≤ g ⁻¹ᵁ U) (h : g '' (V : Set T) = (U : Set S)) : IsFpqcCover (g.resLE U V e) := by
  have := (g.surjective_resLE_iff e).mpr h
  exact IsFpqcCover.of_isOpenMap (g.isOpenMap_resLE hg e)

/-- To identify an open upstairs with the inverse image of one downstairs
along a flat open map it suffices to check descent for covering charts. -/
theorem eq_preimage_of_isFpqcCover_resLE [Flat g] (hg : IsOpenMap g)
    (h : ∀ (W : S.Opens) (Z : T.Opens) (e : Z ≤ g ⁻¹ᵁ W), IsFpqcCover (g.resLE W Z e) →
      (W ≤ U ↔ Z ≤ V)) : V = g ⁻¹ᵁ U := by
  apply eq_of_forall_le_iff
  intro Z
  let W : S.Opens := ⟨g '' (Z : Set T), hg _ Z.isOpen⟩
  have e : Z ≤ g ⁻¹ᵁ W := fun t ht ↦ ⟨t, ht, rfl⟩
  rw [← h W Z e (g.isFpqcCover_resLE_of_image_eq hg e rfl)]
  exact Set.image_subset_iff

end AlgebraicGeometry.Scheme.Hom
