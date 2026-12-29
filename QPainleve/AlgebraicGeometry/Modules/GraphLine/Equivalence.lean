/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage

/-! # The equivalence for graph lines and its two projections -/

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

variable [IsSeparated f]

/-- Over any base, the groupoid of finite type quasi-coherent modules
with affine support and invertible direct image is equivalent to the
product of the discrete set of sections and the groupoid of lines. -/
def graphLineEquiv : Discrete (SplitEpi f) × Core (InvertibleSheaf S) ≌
    f.graphLineProperty.FullSubcategory :=
  f.graphLine.toEssImage.asEquivalence.trans
    (ObjectProperty.fullSubcategoryCongr f.graphLine_essImage)

/-- The forward equivalence lifts the graph functor to the full subcategory. -/
theorem graphLineEquiv_functor_comp_ι :
    f.graphLineEquiv.functor ⋙ f.graphLineProperty.ι = f.graphLine := by rfl

@[simp] theorem graphLineEquiv_functor_obj_obj
    (p : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    (f.graphLineEquiv.functor.obj p).obj = f.graphLine.obj p := by rfl

@[simp] theorem graphLineEquiv_functor_map_hom
    {p q : Discrete (SplitEpi f) × Core (InvertibleSheaf S)} (a : p ⟶ q) :
    (f.graphLineEquiv.functor.map a).hom =
      eqToHom (f.graphLineEquiv_functor_obj_obj p) ≫ f.graphLine.map a ≫
        eqToHom (f.graphLineEquiv_functor_obj_obj q).symm :=
  ObjectProperty.map_hom_of_comp_ι_eq f.graphLineEquiv_functor_comp_ι a
    (f.graphLineEquiv_functor_obj_obj p) (f.graphLineEquiv_functor_obj_obj q)

/-- The forward equivalence followed by the inclusion is the graph functor. -/
def graphLineEquivCompιIso :
    f.graphLineEquiv.functor ⋙ f.graphLineProperty.ι ≅ f.graphLine := Iso.refl _

@[simp] theorem graphLineEquivCompιIso_hom_app
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    f.graphLineEquivCompιIso.hom.app x = eqToHom (f.graphLineEquiv_functor_obj_obj x) := by
  rfl

@[simp] theorem graphLineEquivCompιIso_inv_app
    (x : Discrete (SplitEpi f) × Core (InvertibleSheaf S)) :
    f.graphLineEquivCompιIso.inv.app x = eqToHom (f.graphLineEquiv_functor_obj_obj x).symm := by
  rfl

/-- The inverse equivalence recovers the line by direct image,
naturally in isomorphisms of sheaves. -/
def graphLineEquivInverseSndIso :
    f.graphLineEquiv.inverse ⋙
      CategoryTheory.Prod.snd _ _ ⋙ (SheafOfModules.isInvertible S).ι.core ≅
    f.graphLineProperty.ι ⋙ (pushforward f).core :=
  Functor.isoWhiskerLeft f.graphLineEquiv.inverse f.graphLinePushforwardIso.symm ≪≫
    Functor.isoWhiskerRight f.graphLineEquiv.counitIso
      (f.graphLineProperty.ι ⋙ (pushforward f).core)

@[simp] theorem graphLineEquivInverseSndIso_hom_app_iso
    (M : f.graphLineProperty.FullSubcategory) :
    ((f.graphLineEquivInverseSndIso).hom.app M).iso =
      (f.graphLinePushforwardIso.inv.app (f.graphLineEquiv.inverse.obj M)).iso ≪≫
        (pushforward f).mapIso
          (eqToIso (congrArg Core.of
            (f.graphLineEquiv_functor_obj_obj (f.graphLineEquiv.inverse.obj M))).symm ≪≫
            (f.graphLineEquiv.counitIso.hom.app M).hom.iso) := by
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  erw [eqToHom_refl, Category.id_comp]
  rfl

@[simp] theorem graphLineEquivInverseSndIso_inv_app_iso
    (M : f.graphLineProperty.FullSubcategory) :
    (f.graphLineEquivInverseSndIso.inv.app M).iso =
      (pushforward f).mapIso
          ((f.graphLineEquiv.counitIso.inv.app M).hom.iso ≪≫
            eqToIso (congrArg Core.of
              (f.graphLineEquiv_functor_obj_obj (f.graphLineEquiv.inverse.obj M)))) ≪≫
        (f.graphLinePushforwardIso.hom.app (f.graphLineEquiv.inverse.obj M)).iso := by
  apply Iso.ext
  rw [Iso.trans_hom, Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
  erw [eqToHom_refl, Category.comp_id]
  rfl

/-- Pushing the recovered line along the recovered section gives
the original module. -/
theorem graphLineEquiv_inverse_nonempty_iso_pushforward
    (M : f.graphLineProperty.FullSubcategory) :
    let p := f.graphLineEquiv.inverse.obj M
    Nonempty ((pushforward p.1.as.section_).obj p.2.of.obj ≅ M.obj.of) := by
  intro p
  exact ⟨(eqToIso (graphLine_obj_of f p)).symm ≪≫
    (f.graphLineEquiv.counitIso.hom.app M).hom.iso⟩

/-- The first coordinate of the inverse has exactly the annihilator
of the given sheaf as its ideal. -/
theorem graphLineEquiv_inverse_ker (M : f.graphLineProperty.FullSubcategory) :
    (f.graphLineEquiv.inverse.obj M).1.as.section_.ker = f.graphLineIdeal M := by
  let h := (f.graphLineProperty_iff M.obj).mp M.property
  have hQ := h.choose
  rw [graphLineIdeal_eq _ _ h.choose_spec.choose]
  let p := f.graphLineEquiv.inverse.obj M
  obtain ⟨e⟩ := f.graphLineEquiv_inverse_nonempty_iso_pushforward M
  have := p.1.as.section_.isClosedImmersion_of_comp_eq_id p.1.as.id
  exact (p.1.as.section_.annihilator_eq_ker_of_iso_pushforward_line
    p.2.of h.choose_spec.choose e.symm).symm

end AlgebraicGeometry.Scheme.Hom
