/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.BaseChange.Ideal
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Graph
import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward

/-! # Comparison opens for graph lines on a test scheme -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {X S Y T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g) (M : f.graphLineProperty.FullSubcategory) (t : SplitEpi q)
    (ht : f.graphLineIdeal M ≤ (t.section_ ≫ p).ker)

include H ht

/-- The section selected by the ideal test is automatically closed. -/
theorem isClosedImmersion_of_graphLineIdeal_le_ker : IsClosedImmersion t.section_ := by
  obtain ⟨s, hs, he⟩ := f.exists_closed_section_graphLineIdeal M
  rw [he, H.ker_section_le_ker_iff_eq s t] at ht
  rw [ht]
  exact MorphismProperty.of_isPullback (H.isPullback_baseChangeSection s).flip hs

/-- Its image is the full support of the pulled back family. -/
theorem stalkSupport_eq_range_of_graphLineIdeal_le_ker :
    ((pullback p).obj M.obj.of).stalkSupport = Set.range t.section_ := by
  have := H.isClosedImmersion_of_graphLineIdeal_le_ker M t ht
  obtain ⟨e⟩ := (H.graphLineIdeal_le_ker_iff_iso_pushforward M t).mp ht
  let L : InvertibleSheaf S := ⟨_, M.property.isInvertible_pushforward⟩
  exact stalkSupport_eq_range t.section_ t.section_.isClosedEmbedding
    ((InvertibleSheaf.pullback g).obj L) e

/-- The comparison locus on the test base is the inverse image of
the prescribed open under the morphism selected by the ideal test. -/
theorem preimage_supportInside_of_graphLineIdeal_le_ker (U : X.Opens) :
    g ⁻¹' M.obj.of.supportInside f U = (t.section_ ≫ p) ⁻¹' (U : Set X) := by
  obtain ⟨hQ, hM, -⟩ := (f.graphLineProperty_iff M.obj).mp M.property
  have := M.obj.of.isFiniteType_of_finite_sections fun V hV ↦ hM ⟨V, hV⟩
  rw [← M.obj.of.supportInside_of_isPullback f H,
    supportInside_eq_of_stalkSupport_eq_range t (H.stalkSupport_eq_range_of_graphLineIdeal_le_ker
      M t ht)]
  rfl

end CategoryTheory.IsPullback
