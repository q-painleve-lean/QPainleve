/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Functor.UncurryDiscrete
public import QPainleve.AlgebraicGeometry.Modules.GraphLine.Section
import TauCeti.AlgebraicGeometry.Modules.Stalk.Pushforward

/-! # The groupoid of lines on graphs of sections -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Send a section and an invertible sheaf on the base to the direct
image of that sheaf along the section. Only isomorphisms are retained. -/
def graphLine : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ⥤ Core X.Modules :=
  Functor.uncurry.obj (Discrete.functor fun s : SplitEpi f ↦
    ((SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_).core)

/-- The family of graph lines is the uncurrying of the pushforwards
on individual sections. -/
theorem graphLine_def : f.graphLine =
    Functor.uncurry.obj (Discrete.functor fun s : SplitEpi f ↦
      ((SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_).core) := by rfl

@[simp] theorem graphLine_obj_of (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((graphLine f).obj p).of = (pushforward p.1.as.section_).obj p.2.of.obj := by rfl

/-- On the fibre at one section, an isomorphism is pushed forward unchanged. -/
@[simp] theorem graphLine_map_iso_hom (s : SplitEpi f) {L M : Core (InvertibleSheaf S)}
    (a : L ⟶ M) :
    ((graphLine f).map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M))
      ⟨𝟙 _, a⟩).iso.hom = eqToHom (graphLine_obj_of f (Discrete.mk s, L)) ≫
        (pushforward s.section_).map a.iso.hom.hom ≫
          eqToHom (graphLine_obj_of f (Discrete.mk s, M)).symm := by
  simp only [graphLine, Functor.uncurry_discrete_map]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

section

variable {D : Type*} [Category* D] (G : Core X.Modules ⥤ D)
    (H : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ⥤ D)
    (e : ∀ s : SplitEpi f, ((SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_).core ⋙ G ≅
      CategoryTheory.Prod.sectR (Discrete.mk s) _ ⋙ H)

/-- Compare the image of the graph functor with another functor by giving
a comparison for each section, natural in the invertible sheaf. -/
def graphLineCompIso : f.graphLine ⋙ G ≅ H :=
  Functor.uncurryDiscreteCompIso _ _ _ e

@[simp] theorem graphLineCompIso_hom_app (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.graphLineCompIso G H e).hom.app p =
      G.map (eqToHom (congrArg Core.mk (f.graphLine_obj_of p))) ≫ (e p.1.as).hom.app p.2 := by
  simp only [graphLineCompIso, Functor.uncurryDiscreteCompIso_hom_app]
  erw [eqToHom_refl, G.map_id, Category.id_comp]

@[simp] theorem graphLineCompIso_inv_app (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.graphLineCompIso G H e).inv.app p =
      (e p.1.as).inv.app p.2 ≫ G.map (eqToHom (congrArg Core.mk (f.graphLine_obj_of p)).symm) := by
  simp only [graphLineCompIso, Functor.uncurryDiscreteCompIso_inv_app]
  erw [eqToHom_refl, G.map_id, Category.comp_id]

end

/-- On one section, the graph functor is direct image of the line. -/
def graphLineSectionIso (s : SplitEpi f) :
    ((SheafOfModules.isInvertible S).ι ⋙ pushforward s.section_).core ≅
      CategoryTheory.Prod.sectR (Discrete.mk s) _ ⋙ f.graphLine :=
  Iso.refl _

@[simp] theorem graphLineSectionIso_hom_app_iso (s : SplitEpi f) (M : Core (InvertibleSheaf S)) :
    ((f.graphLineSectionIso s).hom.app M).iso =
      eqToIso (graphLine_obj_of f (Discrete.mk s, M)).symm := by
  erw [eqToIso_refl]
  rfl

@[simp] theorem graphLineSectionIso_inv_app_iso (s : SplitEpi f) (M : Core (InvertibleSheaf S)) :
    ((f.graphLineSectionIso s).inv.app M).iso =
      eqToIso (graphLine_obj_of f (Discrete.mk s, M)) := by
  erw [eqToIso_refl]
  rfl

/-- On graph lines, projection recovers the line functorially. -/
def graphLinePushforwardIso :
    graphLine f ⋙ (pushforward f).core ≅
      CategoryTheory.Prod.snd _ _ ⋙ (SheafOfModules.isInvertible S).ι.core := by
  refine f.graphLineCompIso _ _ fun s ↦ ?_
  exact (Functor.isoWhiskerLeft (SheafOfModules.isInvertible S).ι
    (pushforwardSectionIso f s)).core

@[simp] theorem graphLinePushforwardIso_hom_app_iso
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((graphLinePushforwardIso f).hom.app p).iso =
      (pushforward f).mapIso (eqToIso (graphLine_obj_of f p)) ≪≫
        (pushforwardSectionIso f p.1.as).app p.2.of.obj := by
  simp only [graphLinePushforwardIso, graphLineCompIso_hom_app]
  erw [eqToHom_refl, (pushforward f).core.map_id, Category.id_comp,
    eqToIso_refl, Functor.mapIso_refl, Iso.refl_trans]
  rfl

@[simp] theorem graphLinePushforwardIso_inv_app_iso
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((graphLinePushforwardIso f).inv.app p).iso =
      ((pushforwardSectionIso f p.1.as).app p.2.of.obj).symm ≪≫
        (pushforward f).mapIso (eqToIso (graphLine_obj_of f p).symm) := by
  simp only [graphLinePushforwardIso, graphLineCompIso_inv_app]
  erw [eqToHom_refl, (pushforward f).core.map_id, Category.comp_id,
    eqToIso_refl, Functor.mapIso_refl, Iso.trans_refl]
  rfl

instance graphLine_faithful : (graphLine f).Faithful := by
  have (s : SplitEpi f) : IsImmersion s.section_ :=
    s.section_.isImmersion_of_comp_eq_id s.id
  unfold graphLine
  infer_instance

variable [IsSeparated f]

instance graphLine_full : (graphLine f).Full := by
  have (s : SplitEpi f) : IsClosedImmersion s.section_ :=
    s.section_.isClosedImmersion_of_comp_eq_id s.id
  unfold graphLine
  rw [Functor.full_uncurry_discrete_iff]
  exact fun s t L _ e ↦ eq_of_iso_pushforward_line s t L.of e.iso

end AlgebraicGeometry.Scheme.Hom
