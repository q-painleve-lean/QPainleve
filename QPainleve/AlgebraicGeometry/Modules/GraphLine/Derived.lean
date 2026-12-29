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

end AlgebraicGeometry.Scheme.Hom
