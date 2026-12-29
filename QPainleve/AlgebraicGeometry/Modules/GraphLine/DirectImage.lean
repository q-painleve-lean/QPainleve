/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.SingleDegree
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Excision
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived
import TauCeti.AlgebraicGeometry.Modules.Derived.Locality

/-! # Recognition of a graph from a prescribed line in the derived direct image -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]

/-- Comparison with a presentation on a closed section detects both the
section and the coefficient module. Only the first coefficient need be a line. -/
theorem _root_.CategoryTheory.SplitEpi.nonempty_iso_singleFunctor_pushforward_line_iff
    {f : X ⟶ Y} (s t : SplitEpi f)
    [IsClosedImmersion t.section_] (L : InvertibleSheaf Y) (M : Y.Modules) (n : ℤ) :
    Nonempty ((singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj) ≅
      (singleFunctor X.Modules n).obj ((pushforward t.section_).obj M)) ↔
      s = t ∧ Nonempty (L.obj ≅ M) := by
  constructor
  · rintro ⟨e⟩
    let a := (singleFunctor X.Modules n).preimageIso e
    exact ⟨eq_of_iso_pushforward_line s t L a, ⟨((pushforwardSectionIso f s).app L.obj).symm ≪≫
      (pushforward f).mapIso a ≪≫ (pushforwardSectionIso f t).app M⟩⟩
  · rintro ⟨rfl, ⟨e⟩⟩
    exact ⟨(singleFunctor X.Modules n).mapIso ((pushforward s.section_).mapIso e)⟩

/-- A presentation by a fixed line in any single degree determines its closed section. -/
theorem _root_.CategoryTheory.SplitEpi.existsUnique_closed_section_of_iso_singleFunctor_pushforward
    {f : X ⟶ Y} (s : SplitEpi f) [IsClosedImmersion s.section_]
    (n : ℤ) (L : InvertibleSheaf Y) {K : DerivedCategory X.Modules}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) :
    ∃! t : SplitEpi f, IsClosedImmersion t.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules n).obj ((pushforward t.section_).obj L.obj)) := by
  refine ⟨s, ⟨inferInstance, ⟨e⟩⟩, ?_⟩
  rintro t ⟨_, ⟨a⟩⟩
  exact ((t.nonempty_iso_singleFunctor_pushforward_line_iff s L L.obj n).mp ⟨a.symm ≪≫ e⟩).1

/-- In a single-degree presentation, reconstruction of the closed
section reduces to recognition of the coefficient sheaf as a graph line. -/
theorem existsUnique_closed_section_iff_exists_singleFunctor_pushforward
    {f : X ⟶ Y} {K : DerivedCategory X.Modules} (n : ℤ) (L : InvertibleSheaf Y)
    (h : ∀ M, (K ≅ (singleFunctor X.Modules n).obj M) →
      ((pushforward f).obj M ≅ L.obj) → f.graphLineProperty (Core.mk M)) :
    (∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj))) ↔
      ∃ M, Nonempty ((pushforward f).obj M ≅ L.obj) ∧
        Nonempty (K ≅ (singleFunctor X.Modules n).obj M) := by
  symm
  constructor
  · rintro ⟨M, ⟨d⟩, ⟨e⟩⟩
    have hM := h M e d
    obtain ⟨hq, hM, ha, hL⟩ := (f.graphLineProperty_iff _).1 hM
    obtain ⟨s, hs, _, ⟨a⟩⟩ := f.exists_section_of_invertible_pushforward M hM hL
    let b := e ≪≫ (singleFunctor X.Modules n).mapIso (a ≪≫ (pushforward s.section_).mapIso d)
    exact s.existsUnique_closed_section_of_iso_singleFunctor_pushforward n L b
  · rintro ⟨s, ⟨-, h⟩, -⟩
    exact ⟨_, ⟨(pushforwardSectionIso f s).app L.obj⟩, h⟩


section

variable [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y) {U V : X.Opens}
    [HasDerivedCategory.{w} U.toScheme.Modules] [HasDerivedCategory.{w} V.toScheme.Modules]
    (hUV : U ⊔ V = ⊤) {K : DerivedCategory X.Modules} (hU : IsZero (U.ι.derivedRestrict.obj K))
    [IsAffineHom (V.ι ≫ f)] (hV : DQCoh V.toScheme (V.ι.derivedRestrict.obj K))

section

include hUV hU hV

/-- When the complex vanishes off a relatively affine neighborhood,
its direct image is a given line in degree `n` exactly when it is that line
on a unique closed section, with the original scheme structure. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section
    (n : ℤ) (L : InvertibleSheaf Y) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  rw [f.nonempty_iso_singleFunctor_totalDirectImage_iff_of_isZero_restrict hUV hU hV]
  symm
  apply existsUnique_closed_section_iff_exists_singleFunctor_pushforward
  intro M e d
  let a := (homologyFunctor X.Modules n).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso _ n).app M
  have hu : IsZero (M.restrict U.ι) :=
    ((homologyFunctor U.toScheme.Modules n).map_isZero hU).of_iso
      ((((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K ≪≫
        (Scheme.Modules.restrictFunctor U.ι).mapIso a).symm)
  have : (M.restrict V.ι).IsQuasicoherent :=
    (_root_.SheafOfModules.isQuasicoherent V.toScheme.ringCatSheaf).prop_of_iso
      (((Scheme.Modules.restrictFunctor V.ι).mapDerivedCategoryCompHomologyFunctorIso n).app K ≪≫
        (Scheme.Modules.restrictFunctor V.ι).mapIso a) (DQCoh.mem_iff.mp hV n)
  exact (f.graphLineProperty_iff_isInvertible_pushforward_of_isZero_restrict
    hUV (Core.mk M) hu).2
    ((SheafOfModules.isInvertible Y).prop_of_iso d.symm L.property)

end

/-- On an affine morphism the criterion needs only quasi-coherent cohomology. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_section
    [IsAffineHom f] (hK : DQCoh X K) (n : ℤ) (L : InvertibleSheaf Y) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor Y.Modules n).obj L.obj) ↔
      ∃! s : SplitEpi f, Nonempty (K ≅
        (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) := by
  let := HasDerivedCategory.standard (⊥ : X.Opens).toScheme.Modules
  let := HasDerivedCategory.standard (⊤ : X.Opens).toScheme.Modules
  have : IsEmpty (⊥ : X.Opens).toScheme := ⟨fun x ↦ x.property⟩
  have : IsIso (⊤ : X.Opens).ι := X.topIso.isIso_hom
  have hz := Scheme.Modules.isZero_derivedCategory_of_isEmpty
    ((⊥ : X.Opens).ι.derivedRestrict.obj K)
  rw [f.nonempty_iso_singleFunctor_totalDirectImage_iff_existsUnique_closed_section
    (bot_sup_eq (⊤ : X.Opens)) hz (DQCoh.restrict (⊤ : X.Opens).ι hK)]
  exact existsUnique_congr fun s ↦ and_iff_right (s.section_.isClosedImmersion_of_comp_eq_id s.id)

end

variable (f : X ⟶ Y)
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
    exact ⟨L, s.existsUnique_closed_section_of_iso_singleFunctor_pushforward 0 L a⟩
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
