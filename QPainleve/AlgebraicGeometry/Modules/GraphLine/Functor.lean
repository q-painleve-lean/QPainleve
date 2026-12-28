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

@[simp] theorem graphLine_obj_of (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((graphLine f).obj p).of = (pushforward p.1.as.section_).obj p.2.of.obj := by rfl

/-- On the fibre at one section, an isomorphism is pushed forward unchanged. -/
@[simp] theorem graphLine_map_iso_hom (s : SplitEpi f) {L M : Core (InvertibleSheaf S)}
    (a : L ⟶ M) :
    ((graphLine f).map (X := (Discrete.mk s, L)) (Y := (Discrete.mk s, M))
      ⟨𝟙 _, a⟩).iso.hom = eqToHom (graphLine_obj_of f (Discrete.mk s, L)) ≫
        (pushforward s.section_).map a.iso.hom.hom ≫
          eqToHom (graphLine_obj_of f (Discrete.mk s, M)).symm := by
  simp only [graphLine, Functor.uncurry_obj_map, Discrete.functor_map,
    NatTrans.id_app, Category.id_comp, Discrete.functor_obj]
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

/-- Projection splits the direct image along a section. -/
def pushforwardSectionIso (s : SplitEpi f) :
    pushforward s.section_ ⋙ pushforward f ≅ 𝟭 S.Modules :=
  pushforwardComp s.section_ f ≪≫ pushforwardCongr s.id ≪≫ pushforwardId S

/-- On graph lines, projection recovers the line functorially. -/
def graphLinePushforwardIso :
    graphLine f ⋙ (pushforward f).core ≅
      CategoryTheory.Prod.snd _ _ ⋙ (SheafOfModules.isInvertible S).ι.core := by
  unfold graphLine
  refine Functor.uncurryDiscreteCompIso _ _ _ fun s ↦ ?_
  refine NatIso.ofComponents (fun L ↦ Core.isoMk ((pushforwardSectionIso f s).app L.of.obj)) ?_
  intro L N a
  apply Core.hom_ext
  exact (pushforwardSectionIso f s).hom.naturality a.iso.hom.hom

@[simp] theorem graphLinePushforwardIso_hom_app_iso
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    ((graphLinePushforwardIso f).hom.app p).iso =
      (pushforward f).mapIso (eqToIso (graphLine_obj_of f p)) ≪≫
        (pushforwardSectionIso f p.1.as).app p.2.of.obj := by
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
  erw [eqToHom_refl, (pushforward f).map_id, Category.id_comp]
  simp only [graphLinePushforwardIso, id, Functor.uncurryDiscreteCompIso_hom_app]
  rfl

variable [IsSeparated f]

instance graphLine_faithful : (graphLine f).Faithful := by
  have (s : SplitEpi f) : IsClosedImmersion s.section_ :=
    s.section_.isClosedImmersion_of_comp_eq_id s.id
  unfold graphLine
  infer_instance

instance graphLine_full : (graphLine f).Full := by
  have (s : SplitEpi f) : IsClosedImmersion s.section_ :=
    s.section_.isClosedImmersion_of_comp_eq_id s.id
  unfold graphLine
  rw [Functor.full_uncurry_discrete_iff]
  exact fun s t L _ e ↦ eq_of_iso_pushforward_line s t L.of e.iso

end AlgebraicGeometry.Scheme.Hom
