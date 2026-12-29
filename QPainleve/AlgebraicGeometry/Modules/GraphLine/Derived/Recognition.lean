/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Neighborhood.Criterion
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Descent
public import QPainleve.AlgebraicGeometry.Modules.SingleVectorBundle.Basic

/-! # Recognition of graph lines without a prescribed coefficient -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) (n : ℤ) (K : DerivedCategory X.Modules)

/-- A graph line determines its closed support and the direct image line.
Conversely these intrinsic conditions recover the graph without first
choosing the line bundle. -/
theorem singleCore_graphLineProperty_iff_isClosedEmbedding :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      DQCoh X K ∧ IsClosed (cohomologySupport K) ∧
        Topology.IsClosedEmbedding ((cohomologySupport K).domRestrict f) ∧
        isSingleVectorBundle S n 1 (f.totalDirectImage.obj K) := by
  rw [singleCore_graphLineProperty_iff_exists_closed, isSingleVectorBundle_one_iff]
  have h :=
    f.existsUnique_closed_section_iff_isClosed_cohomologySupport_isClosedEmbedding_iso_singleFunctor
      K n
  constructor
  · rintro ⟨s, hs, L, ⟨e⟩⟩
    have hu : ∃! t : SplitEpi f, IsClosedImmersion t.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward t.section_).obj L.obj)) := by
      refine ⟨s, ⟨hs, ⟨e⟩⟩, ?_⟩
      rintro t ⟨_, ⟨d⟩⟩
      exact ((t.nonempty_iso_singleFunctor_pushforward_line_iff s L L.obj n).mp ⟨d.symm ≪≫ e⟩).1
    obtain ⟨hK, hc, hi, hL⟩ := (h L).mp hu
    exact ⟨hK, hc, hi, L, hL⟩
  · rintro ⟨hK, hc, hi, L, hL⟩
    obtain ⟨s, hs, e⟩ := ((h L).mpr ⟨hK, hc, hi, hL⟩).exists
    exact ⟨s, hs, L, e⟩

/-- It is equivalent to require local affine neighbourhoods of the
closure of the support. Closedness of the support then follows. -/
theorem singleCore_graphLineProperty_iff_hasLocallyAffineNeighborhood :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      DQCoh X K ∧ f.HasLocallyAffineNeighborhood (closure (cohomologySupport K)) ∧
        isSingleVectorBundle S n 1 (f.totalDirectImage.obj K) := by
  constructor
  · intro h
    obtain ⟨hK, hc, hi, hF⟩ := (f.singleCore_graphLineProperty_iff_isClosedEmbedding n K).mp h
    rw [hc.closure_eq]
    exact ⟨hK, f.hasLocallyAffineNeighborhood_of_isClosedMap_of_injOn hi.isClosedMap
      (Set.injOn_iff_injective.mpr hi.injective), hF⟩
  · rintro ⟨hK, ha, hF⟩
    obtain ⟨L, hL⟩ := (isSingleVectorBundle_one_iff _ _).mp hF
    obtain ⟨s, hs, e⟩ :=
      ((f.existsUnique_closed_section_iff_of_hasLocallyAffineNeighborhood hK ha n L).mpr hL).exists
    exact (f.singleCore_graphLineProperty_iff_exists_closed n _).mpr ⟨s, hs, L, e⟩

end AlgebraicGeometry.Scheme.Hom
