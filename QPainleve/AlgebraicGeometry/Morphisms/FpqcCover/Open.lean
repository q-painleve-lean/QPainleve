/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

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

/-- Openness is inherited by restrictions to compatible charts. -/
theorem isOpenMap_resLE (hg : IsOpenMap g) (e : V ≤ g ⁻¹ᵁ U) :
    IsOpenMap (g.resLE U V e) := by
  rw [U.ι.isOpenEmbedding.isOpenMap_iff]
  change IsOpenMap (g.resLE U V e ≫ U.ι)
  rw [resLE_comp_ι]
  exact hg.comp V.ι.isOpenEmbedding.isOpenMap

/-- The restriction covers its target exactly when that target is the
image of the source chart. -/
theorem surjective_resLE_iff (e : V ≤ g ⁻¹ᵁ U) :
    Surjective (g.resLE U V e) ↔ g '' (V : Set T) = (U : Set S) := by
  constructor
  · intro h
    apply Set.Subset.antisymm (Set.image_subset_iff.mpr e)
    intro x hx
    obtain ⟨v, hv⟩ := h.surj (⟨x, hx⟩ : U)
    exact ⟨v.val, v.property, (g.coe_resLE_apply e v).symm.trans (congrArg Subtype.val hv)⟩
  · intro h
    constructor
    intro x
    obtain ⟨v, hv, he⟩ := show x.val ∈ g '' (V : Set T) by rw [h]; exact x.property
    exact ⟨⟨v, hv⟩, Subtype.ext ((g.coe_resLE_apply e _).trans he)⟩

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
