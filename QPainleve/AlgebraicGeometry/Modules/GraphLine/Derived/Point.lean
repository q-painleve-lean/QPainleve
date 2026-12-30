/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Descent
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-! # Derived graph lines over a one-point base -/

public section

open CategoryTheory MonoidalCategory DerivedCategory AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u v

namespace AlgebraicGeometry.Scheme.Hom

/-- On a base with at most one point all line bundles are trivial and all
sections are closed. Over a field this tests for the structure sheaf of
a rational point, placed in the specified degree. -/
theorem singleCore_graphLineProperty_iff_exists_section_of_subsingleton
    {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [Subsingleton S]
    (f : X ⟶ S) (n : ℤ) (K : Core (DerivedCategory X.Modules)) :
    f.graphLineProperty.singleCore n K ↔
      ∃ s : SplitEpi f, Nonempty (K.of ≅ (singleFunctor X.Modules n).obj
        ((pushforward s.section_).obj (𝟙_ S.Modules))) := by
  have hc (s : SplitEpi f) : IsClosedImmersion s.section_ :=
    AlgebraicGeometry.isClosedImmersion_of_comp_eq_id f _ s.id
  rw [singleCore_graphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨s, -, L, ⟨e⟩⟩
    have := LineBundleClass.subsingleton_of_discreteTopology (X := S)
    obtain ⟨i⟩ := LineBundleClass.mk_eq_one_iff.mp
      (show LineBundleClass.mk L = 1 from Subsingleton.elim _ _)
    exact ⟨s, ⟨e ≪≫ (singleFunctor _ n).mapIso ((pushforward s.section_).mapIso i)⟩⟩
  · rintro ⟨s, h⟩
    exact ⟨s, hc s, ⟨𝟙_ S.Modules, inferInstance⟩, h⟩

end AlgebraicGeometry.Scheme.Hom
