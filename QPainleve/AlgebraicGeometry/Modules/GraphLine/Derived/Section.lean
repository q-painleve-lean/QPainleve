/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Derived.Descent
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Section
import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion

/-! # Recognition of graph lines by the essential image of a section -/

public section

open CategoryTheory DerivedCategory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} S.Modules] (f : X ⟶ S) (n : ℤ)
    (K : DerivedCategory X.Modules)

/-- If a complex pushes forward to a given module in degree `n`, membership in
the essential image of any closed section is equivalent to the corresponding
ordinary section presentation. No assumption on the support of the complex is needed. -/
theorem mem_essImage_totalDirectImage_section_iff_of_iso_singleFunctor
    {M : S.Modules} (e : f.totalDirectImage.obj K ≅ (singleFunctor _ n).obj M)
    (s : SplitEpi f) [IsClosedImmersion s.section_] :
    s.section_.totalDirectImage.essImage K ↔
      Nonempty (K ≅ (singleFunctor X.Modules n).obj ((pushforward s.section_).obj M)) := by
  let G := pushforward s.section_
  let a := s.section_.totalDirectImage.mapIso e ≪≫
    G.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫ (G.mapDerivedCategorySingleFunctor n).app _
  rw [f.mem_essImage_totalDirectImage_section_iff]
  exact ⟨fun ⟨i⟩ ↦ ⟨i ≪≫ a⟩, fun ⟨i⟩ ↦ ⟨i ≪≫ a.symm⟩⟩

/-- If just one cohomology sheaf of the total direct image is invertible,
at most one closed section can carry the complex. Other cohomology sheaves
can be arbitrary, even in infinitely many degrees. -/
theorem subsingleton_closed_sections_of_isInvertible_homology_totalDirectImage
    (h : SheafOfModules.isInvertible S
      ((homologyFunctor S.Modules n).obj (f.totalDirectImage.obj K))) :
    Set.Subsingleton {s : SplitEpi f | IsClosedImmersion s.section_ ∧
      s.section_.totalDirectImage.essImage K} := by
  let L : InvertibleSheaf S := ⟨_, h⟩
  have a (s : SplitEpi f) (hs : IsClosedImmersion s.section_ ∧
      s.section_.totalDirectImage.essImage K) :
      Nonempty ((homologyFunctor X.Modules n).obj K ≅ (pushforward s.section_).obj L.obj) := by
    obtain ⟨hs, hK⟩ := hs
    obtain ⟨i⟩ := (f.mem_essImage_totalDirectImage_section_iff s K).mp hK
    let G := pushforward s.section_
    exact ⟨(homologyFunctor _ n).mapIso (i ≪≫ G.rightDerivedFunctorIsoMapDerivedCategory.app _) ≪≫
      (G.mapDerivedCategoryCompHomologyFunctorIso n).app _⟩
  intro s hs t ht
  have := ht.1
  obtain ⟨i⟩ := a s hs
  obtain ⟨j⟩ := a t ht
  exact eq_of_iso_pushforward_line s t L (i.symm ≪≫ j)

/-- A graph line in any degree is characterized by two intrinsic conditions.
Its total direct image is a line in that degree and it belongs to the essential
image of a unique closed section acting on the entire unbounded derived category. -/
theorem singleCore_graphLineProperty_iff_existsUnique_essImage_totalDirectImage :
    f.graphLineProperty.singleCore n (Core.mk K) ↔
      (∃ L : InvertibleSheaf S,
        Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L.obj)) ∧
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧
        s.section_.totalDirectImage.essImage K := by
  rw [singleCore_graphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨s, hs, L, ⟨a⟩⟩
    let G := pushforward s.section_
    let b := a ≪≫ ((G.mapDerivedCategorySingleFunctor n).app L.obj).symm ≪≫
      G.rightDerivedFunctorIsoMapDerivedCategory.symm.app _
    let e := f.totalDirectImage.mapIso b ≪≫
      (f.totalDirectImageSectionIso s).app ((singleFunctor _ n).obj L.obj)
    have h : IsClosedImmersion s.section_ ∧ s.section_.totalDirectImage.essImage K :=
      ⟨hs, _, ⟨b.symm⟩⟩
    refine ⟨⟨L, ⟨e⟩⟩, s, h, ?_⟩
    have d := (homologyFunctor _ n).mapIso e ≪≫
      (singleFunctorCompHomologyFunctorIso _ n).app L.obj
    exact fun _ ht ↦ f.subsingleton_closed_sections_of_isInvertible_homology_totalDirectImage
      n K ((SheafOfModules.isInvertible S).prop_of_iso d.symm L.property) ht h
  · rintro ⟨⟨L, ⟨e⟩⟩, s, ⟨hs, h⟩, -⟩
    exact ⟨s, hs, L, (f.mem_essImage_totalDirectImage_section_iff_of_iso_singleFunctor
      n K e s).mp h⟩

end AlgebraicGeometry.Scheme.Hom
