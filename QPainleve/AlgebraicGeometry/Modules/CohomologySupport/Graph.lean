/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.Pushforward
import QPainleve.Topology.Maps.Retraction

/-! # Support of a line placed on a closed graph -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u v

namespace AlgebraicGeometry.Scheme.Modules

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    {K : DerivedCategory X.Modules}

/-- A line placed in any degree on a closed subspace has exactly that
subspace as its cohomology support. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.cohomologySupport_eq_range
    (i : S ⟶ X) (hi : Topology.IsClosedEmbedding i) (L : InvertibleSheaf S)
    {n : ℤ} (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward i).obj L.obj)) :
    cohomologySupport K = Set.range i := by
  rw [cohomologySupport_eq_of_iso e, cohomologySupport_singleFunctor,
    stalkSupport_eq_range i hi L (Iso.refl _)]

/-- For a closed graph the underlying support maps homeomorphically to
the base, independently of any separation hypothesis on the ambient map. -/
theorem _root_.CategoryTheory.SplitEpi.isHomeomorph_domRestrict_cohomologySupport
    {f : X ⟶ S} (s : SplitEpi f) [IsClosedImmersion s.section_] (L : InvertibleSheaf S)
    {n : ℤ} (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) :
    IsHomeomorph ((cohomologySupport K).domRestrict f) := by
  rw [s.section_.cohomologySupport_eq_range s.section_.isClosedEmbedding L e]
  have hs : Function.LeftInverse (⇑f) (⇑s.section_) :=
    fun x ↦ by rw [← Scheme.Hom.comp_apply, s.id]; rfl
  exact hs.isHomeomorph_domRestrict_range f.continuous s.section_.continuous

end AlgebraicGeometry.Scheme.Modules
