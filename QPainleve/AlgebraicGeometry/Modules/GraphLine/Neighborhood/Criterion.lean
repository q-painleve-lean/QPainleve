/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Neighborhood.Fiber
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Graph
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.Finite

/-! # Intrinsic graph criterion from the topological support and the direct image -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S)

/-- An intrinsic test for a prescribed line on a unique closed graph.
The topological map on supports need only be a closed embedding. Its
surjectivity follows from the condition on the direct image. The section
and the presentation are over the original schemes. -/
theorem
    existsUnique_closed_section_iff_isClosed_cohomologySupport_isClosedEmbedding_iso_singleFunctor
    (K : DerivedCategory X.Modules) (n : ℤ) (L : InvertibleSheaf S) :
    (∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj))) ↔
      DQCoh X K ∧ IsClosed (cohomologySupport K) ∧
        Topology.IsClosedEmbedding ((cohomologySupport K).domRestrict f) ∧
        Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L.obj) := by
  have he (hK : DQCoh X K) (hc : IsClosed (cohomologySupport K))
      (hi : Topology.IsClosedEmbedding ((cohomologySupport K).domRestrict f)) :=
    f.nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section_of_injOn
      hK hc hi.isClosedMap (Set.injOn_iff_injective.mpr hi.injective) n L
  constructor
  · intro h
    obtain ⟨s, hs, ⟨e⟩⟩ := h.exists
    have hK : DQCoh X K := (DQCoh X).prop_of_iso e.symm
      ((DQCoh.singleFunctor_obj_mem_iff _ _).mpr inferInstance)
    have hc : IsClosed (cohomologySupport K) := by
      rw [cohomologySupport_eq_range s.section_ s.section_.isClosedEmbedding L e]
      exact s.section_.isClosedEmbedding.isClosed_range
    have hi := (s.isHomeomorph_domRestrict_cohomologySupport L e).isClosedEmbedding
    exact ⟨hK, hc, hi, (he hK hc hi).mpr h⟩
  · rintro ⟨hK, hc, hi, h⟩
    exact (he hK hc hi).mp h

end AlgebraicGeometry.Scheme.Hom
