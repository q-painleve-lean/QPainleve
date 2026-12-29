/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.DirectImage

/-! # Recognition of graph lines by restriction around the support -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent
open AlgebraicGeometry.Scheme.Modules

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] (f : X ⟶ Y)
    {U V : X.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    [HasDerivedCategory.{w} V.toScheme.Modules]
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))
    [IsAffineHom (V.ι ≫ f)] (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

/-- A graph line has a unique closed support section for its coefficient line. -/
theorem derivedGraphLineProperty_iff_exists_line_existsUnique_closed_section :
    f.derivedGraphLineProperty K ↔ ∃ L : InvertibleSheaf Y,
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj L.obj)) := by
  rw [derivedGraphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨s, hs, L, ⟨a⟩⟩
    refine ⟨L, s, ⟨hs, ⟨a⟩⟩, ?_⟩
    rintro t ⟨_, ⟨b⟩⟩
    exact ((t.nonempty_iso_singleFunctor_pushforward_line_iff s L L.obj 0).mp
      ⟨b.symm ≪≫ a⟩).1
  · rintro ⟨L, s, ⟨hs, a⟩, -⟩
    exact ⟨s, hs, L, a⟩

include hUV hU hV in
/-- On an affine neighborhood containing the support, the graph-line condition
can be checked after restriction. Closedness is recovered on the entire scheme. -/
theorem derivedGraphLineProperty_iff_of_isZero_restrict :
    f.derivedGraphLineProperty K ↔
      (V.ι ≫ f).derivedGraphLineProperty (V.ι.derivedRestrict.obj K) := by
  let := HasDerivedCategory.standard Y.Modules
  obtain ⟨e⟩ := f.nonempty_totalDirectImage_iso_of_isZero_restrict hUV hU
  rw [derivedGraphLineProperty_iff_exists_line_existsUnique_closed_section,
    derivedGraphLineProperty_iff_exists_line_existsUnique_closed_section]
  refine exists_congr fun L ↦ ?_
  rw [← f.nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section hUV hU hV]
  refine Iff.trans ?_
    (((V.ι ≫ f).nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_section
      hV 0 L).trans (existsUnique_congr fun s ↦
        (and_iff_right (s.section_.isClosedImmersion_of_comp_eq_id s.id)).symm))
  exact ⟨fun ⟨a⟩ ↦ ⟨e.symm ≪≫ a⟩, fun ⟨b⟩ ↦ ⟨e ≪≫ b⟩⟩

end AlgebraicGeometry.Scheme.Hom
