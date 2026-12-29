/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Graph lines in degree zero

Place the groupoid of graph lines in the derived category. Membership only
requires the existence of a presentation. No section or trivialization is fixed.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe w u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] (f : X ⟶ S)

/-- The essential image of graph lines placed in degree zero. -/
def derivedGraphLineProperty : ObjectProperty (DerivedCategory X.Modules) :=
  f.graphLineProperty.map (Core.inclusion _ ⋙ singleFunctor X.Modules 0)

instance : f.derivedGraphLineProperty.IsClosedUnderIsomorphisms := by
  unfold derivedGraphLineProperty
  infer_instance

/-- A graph presentation in the derived category, with closedness of the
section explicit even when the structure map is not separated. -/
theorem derivedGraphLineProperty_iff_exists_closed (K : DerivedCategory X.Modules) :
    f.derivedGraphLineProperty K ↔
      ∃ s : SplitEpi f, IsClosedImmersion s.section_ ∧ ∃ L : InvertibleSheaf S,
        Nonempty (K ≅ (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj L.obj)) := by
  rw [derivedGraphLineProperty, ObjectProperty.prop_map_iff]
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    obtain ⟨s, hs, L, ⟨i⟩⟩ := (f.graphLineProperty_iff_exists_closed M).mp hM
    exact ⟨s, hs, L, ⟨e.symm ≪≫ (singleFunctor X.Modules 0).mapIso i⟩⟩
  · rintro ⟨s, hs, L, ⟨e⟩⟩
    refine ⟨Core.mk ((pushforward s.section_).obj L.obj), ?_, ⟨e.symm⟩⟩
    exact (f.graphLineProperty_iff_exists_closed _).mpr ⟨s, hs, L, ⟨Iso.refl _⟩⟩

theorem derivedGraphLineProperty_iff (K : DerivedCategory X.Modules) :
    f.derivedGraphLineProperty K ↔ K.IsGE 0 ∧ K.IsLE 0 ∧
      f.graphLineProperty (Core.mk ((homologyFunctor X.Modules 0).obj K)) := by
  rw [derivedGraphLineProperty, ObjectProperty.prop_map_iff]
  constructor
  · rintro ⟨M, hM, ⟨e⟩⟩
    change (singleFunctor X.Modules 0).obj M.of ≅ K at e
    refine ⟨TStructure.t.isGE_of_iso e 0, TStructure.t.isLE_of_iso e 0, ?_⟩
    exact f.graphLineProperty.prop_of_iso (Core.isoMk
      (((singleFunctorCompHomologyFunctorIso X.Modules 0).app M.of).symm ≪≫
        (homologyFunctor X.Modules 0).mapIso e)) hM
  · rintro ⟨_, _, h⟩
    exact ⟨_, h, ⟨(isoSingleFunctorHomology K 0).symm⟩⟩

@[simp] theorem derivedGraphLineProperty_singleFunctor_zero_iff (M : X.Modules) :
    f.derivedGraphLineProperty ((singleFunctor X.Modules 0).obj M) ↔
      f.graphLineProperty (Core.mk M) := by
  rw [derivedGraphLineProperty_iff]
  have e : Core.mk ((homologyFunctor X.Modules 0).obj ((singleFunctor X.Modules 0).obj M)) ≅
      Core.mk M := Core.isoMk ((singleFunctorCompHomologyFunctorIso X.Modules 0).app M)
  rw [f.graphLineProperty.prop_iff_of_iso e, and_iff_right (by infer_instance),
    and_iff_right (by infer_instance)]

/-- Comparison with a presentation on a closed section detects both the
section and the coefficient module. Only the first coefficient need be a line. -/
theorem _root_.CategoryTheory.SplitEpi.nonempty_iso_singleFunctor_pushforward_line_iff
    {f : X ⟶ S} (s t : SplitEpi f)
    [IsClosedImmersion t.section_] (L : InvertibleSheaf S) (M : S.Modules) (n : ℤ) :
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
    {f : X ⟶ S} (s : SplitEpi f) [IsClosedImmersion s.section_]
    (n : ℤ) (L : InvertibleSheaf S) {K : DerivedCategory X.Modules}
    (e : K ≅ (singleFunctor X.Modules n).obj ((pushforward s.section_).obj L.obj)) :
    ∃! t : SplitEpi f, IsClosedImmersion t.section_ ∧ Nonempty (K ≅
      (singleFunctor X.Modules n).obj ((pushforward t.section_).obj L.obj)) := by
  refine ⟨s, ⟨inferInstance, ⟨e⟩⟩, ?_⟩
  rintro t ⟨_, ⟨a⟩⟩
  exact ((t.nonempty_iso_singleFunctor_pushforward_line_iff s L L.obj n).mp ⟨a.symm ≪≫ e⟩).1

/-- In a single-degree presentation, reconstruction of the closed
section reduces to recognition of the coefficient sheaf as a graph line. -/
theorem existsUnique_closed_section_iff_exists_singleFunctor_pushforward
    {f : X ⟶ S} {K : DerivedCategory X.Modules} (n : ℤ) (L : InvertibleSheaf S)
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

/-- A graph line has a unique closed support section for its coefficient line. -/
theorem derivedGraphLineProperty_iff_exists_line_existsUnique_closed_section
    {K : DerivedCategory X.Modules} :
    f.derivedGraphLineProperty K ↔ ∃ L : InvertibleSheaf S,
      ∃! s : SplitEpi f, IsClosedImmersion s.section_ ∧ Nonempty (K ≅
        (singleFunctor X.Modules 0).obj ((pushforward s.section_).obj L.obj)) := by
  rw [derivedGraphLineProperty_iff_exists_closed]
  constructor
  · rintro ⟨s, hs, L, ⟨a⟩⟩
    exact ⟨L, s.existsUnique_closed_section_of_iso_singleFunctor_pushforward 0 L a⟩
  · rintro ⟨L, s, ⟨hs, a⟩, -⟩
    exact ⟨s, hs, L, a⟩

end AlgebraicGeometry.Scheme.Hom
