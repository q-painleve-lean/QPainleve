/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # Closedness of an immersion from the support of a module -/

public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} {U V : X.Opens}

/-- A closed immersion into one member of a two-open cover is closed in the
ambient scheme if the direct image of a module of full support vanishes
on the other member. -/
theorem isClosedImmersion_comp_ι_of_isZero_restrict_pushforward_of_stalkSupport_eq_univ
    (i : Y ⟶ V.toScheme) [IsClosedImmersion i] (hUV : U ⊔ V = ⊤)
    (M : Y.Modules) (hM : M.stalkSupport = Set.univ)
    (h : IsZero (((pushforward (i ≫ V.ι)).obj M).restrict U.ι)) :
    IsClosedImmersion (i ≫ V.ι) := by
  have hr := (i ≫ V.ι).image_stalkSupport_subset_compl_of_isZero_restrict_pushforward
    (i ≫ V.ι).isEmbedding.isInducing M h
  rw [hM, Set.image_univ] at hr
  obtain ⟨C, hC, e⟩ := V.ι.isOpenEmbedding.isInducing.image_eq_isClosed_inter_range
    i.isClosedEmbedding.isClosed_range
  have hv : (U : Set X)ᶜ ⊆ Set.range V.ι := by
    rw [V.range_ι]
    intro x hx
    have hx' : x ∈ U ⊔ V := hUV.symm ▸ TopologicalSpace.Opens.mem_top x
    exact Or.resolve_left hx' hx
  refine IsClosedImmersion.of_isPreimmersion _ ?_
  rw [show ⇑(i ≫ V.ι) = V.ι ∘ i from rfl, Set.range_comp, e] at hr ⊢
  rw [show C ∩ Set.range V.ι = C ∩ (U : Set X)ᶜ from
    Set.Subset.antisymm (Set.subset_inter Set.inter_subset_left hr)
      (Set.inter_subset_inter_right _ hv)]
  exact hC.inter U.isOpen.isClosed_compl

end AlgebraicGeometry.Scheme.Hom
