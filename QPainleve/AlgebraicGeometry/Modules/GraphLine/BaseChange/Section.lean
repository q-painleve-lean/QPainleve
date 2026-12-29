/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Functor
public import QPainleve.CategoryTheory.Limits.Shapes.Pullback.Section
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.LineBaseChange

/-! # Graph lines and arbitrary cartesian squares -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.IsPullback

variable {S T X Y : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S} {p : Y ⟶ X} {q : Y ⟶ T}
    (H : IsPullback p q f g)

/-- Simultaneous pullback of a section and a line on its base. -/
@[expose] def sectionLinePullback :
    Discrete (SplitEpi f) × Core (InvertibleSheaf S) ⥤
      Discrete (SplitEpi q) × Core (InvertibleSheaf T) :=
  (Discrete.functor fun s ↦ Discrete.mk (H.baseChangeSection s)).prod
    (InvertibleSheaf.pullback g).core

@[simp] theorem sectionLinePullback_obj (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    H.sectionLinePullback.obj x =
      (Discrete.mk (H.baseChangeSection x.1.as), (InvertibleSheaf.pullback g).core.obj x.2) := rfl

@[simp] theorem sectionLinePullback_map_snd
    {x y : Discrete (SplitEpi f) × Core (InvertibleSheaf S)} (a : x ⟶ y) :
    (H.sectionLinePullback.map a).2 = (InvertibleSheaf.pullback g).core.map a.2 := rfl

variable [IsSeparated f]

/-- Forming graph lines commutes naturally with every change of base. -/
def graphLineIso :
    f.graphLine ⋙ (pullback p).core ≅ H.sectionLinePullback ⋙ q.graphLine := by
  refine f.graphLineCompIso _ _ fun s ↦ ?_
  have := s.section_.isClosedImmersion_of_comp_eq_id s.id
  exact (H.isPullback_baseChangeSection s).flip.pushforwardLineIso.core ≪≫
    Functor.isoWhiskerLeft (InvertibleSheaf.pullback g).core
      (q.graphLineSectionIso (H.baseChangeSection s))

@[simp] theorem graphLineIso_hom_app_iso
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((H.graphLineIso.hom.app x).iso).hom =
      (pullback p).map (eqToHom (f.graphLine_obj_of x)) ≫
        (pushforwardBaseChange (H.isPullback_baseChangeSection x.1.as).flip.toCommSq).app
          x.2.of.obj ≫ eqToHom (q.graphLine_obj_of (H.sectionLinePullback.obj x)).symm := by
  simp only [graphLineIso, Scheme.Hom.graphLineCompIso_hom_app]
  have := x.1.as.section_.isClosedImmersion_of_comp_eq_id x.1.as.id
  erw [coreCategory_comp_iso, Iso.trans_hom, Functor.core_map_iso_hom]
  rw [← Core.inclusion_map, eqToHom_map]
  rw [← (H.isPullback_baseChangeSection x.1.as).flip.pushforwardLineIso_hom_app x.2.of]
  refine congrArg ((pullback p).map (eqToHom (f.graphLine_obj_of x)) ≫ ·) ?_
  refine congrArg (((H.isPullback_baseChangeSection x.1.as).flip.pushforwardLineIso.hom.app
    x.2.of) ≫ ·) ?_
  exact congrArg Iso.hom (q.graphLineSectionIso_hom_app_iso (H.baseChangeSection x.1.as)
    ((InvertibleSheaf.pullback g).core.obj x.2))

end CategoryTheory.IsPullback
