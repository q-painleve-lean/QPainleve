/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Derived.BaseChange
import TauCeti.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # Open base change with a chart in the preimage -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v' w w'

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} Y.Modules]
    (f : X ⟶ Y)

variable {U : Y.Opens} [HasDerivedCategory.{w} U.toScheme.Modules]
    {Z : Scheme.{u}} [HasDerivedCategory.{w'} Z.Modules] {j : Z ⟶ X} [IsOpenImmersion j]
    {g : Z ⟶ U.toScheme}

section

variable [HasDerivedCategory (f ⁻¹ᵁ U).toScheme.Modules]
    (a : Z ⟶ (f ⁻¹ᵁ U).toScheme) [IsOpenImmersion a]
    (hj : a ≫ (f ⁻¹ᵁ U).ι = j) (hg : a ≫ f ∣_ U = g)

/-- Compare the restriction of the direct image with the direct image
computed on an open chart in the preimage. -/
def restrictTotalDirectImageHom :
    f.totalDirectImage ⋙ U.ι.derivedRestrict ⟶ j.derivedRestrict ⋙ g.totalDirectImage :=
  let r := (f ⁻¹ᵁ U).ι.derivedRestrict
  let t := (f ∣_ U).totalDirectImage
  let e := a.derivedRestrictComp (f ⁻¹ᵁ U).ι j hj
  let d := a.totalDirectImageCompIsoOfIsOpenImmersionOfEq (f ∣_ U) hg
  (f.restrictTotalDirectImageIso U).hom ≫
    Functor.whiskerRight ((Functor.rightUnitor r).inv ≫
      Functor.whiskerLeft r a.derivedRestrictAdjunction.unit ≫ (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight e.hom _) t ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ d.inv

@[reassoc, simp]
lemma restrictTotalDirectImageHom_app (K : DerivedCategory X.Modules) :
    (f.restrictTotalDirectImageHom a hj hg).app K =
      (f.restrictTotalDirectImageIso U).hom.app K ≫
        (f ∣_ U).totalDirectImage.map
          (a.derivedRestrictAdjunction.unit.app ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K)) ≫
        (f ∣_ U).totalDirectImage.map (a.totalDirectImage.map
          ((a.derivedRestrictComp (f ⁻¹ᵁ U).ι j hj).hom.app K)) ≫
        (a.totalDirectImageCompIsoOfIsOpenImmersionOfEq (f ∣_ U) hg).inv.app
          (j.derivedRestrict.obj K) := by
  simp [restrictTotalDirectImageHom]

/-- It suffices that the restriction unit become invertible after direct image. -/
lemma isIso_restrictTotalDirectImageHom_app_iff (K : DerivedCategory X.Modules) :
    IsIso ((f.restrictTotalDirectImageHom a hj hg).app K) ↔
      IsIso ((f ∣_ U).totalDirectImage.map
        (a.derivedRestrictAdjunction.unit.app ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K))) := by
  rw [restrictTotalDirectImageHom_app, isIso_comp_left_iff, isIso_comp_right_iff]

end

variable (h : IsPullback g j U.ι f)

/-- Open base change for a Cartesian presentation of the inverse image of `U`. -/
def restrictTotalDirectImageIsoOfIsPullback :
    f.totalDirectImage ⋙ U.ι.derivedRestrict ≅ j.derivedRestrict ⋙ g.totalDirectImage := by
  let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
  let h' := isPullback_morphismRestrict f U
  let a := (IsPullback.isoIsPullback _ _ h h').hom
  let c := f.restrictTotalDirectImageHom a (IsPullback.isoIsPullback_hom_snd _ _ h h')
    (IsPullback.isoIsPullback_hom_fst _ _ h h')
  have (K : DerivedCategory X.Modules) : IsIso (c.app K) := by
    unfold c
    rw [isIso_restrictTotalDirectImageHom_app_iff]
    infer_instance
  have := NatIso.isIso_of_isIso_app c
  exact asIso c

/-- In a cartesian square the comparison on the chart is the forward
map of the open base change isomorphism. -/
@[simp]
lemma restrictTotalDirectImageIsoOfIsPullback_hom :
    let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
    let h' := isPullback_morphismRestrict f U
    let a := (IsPullback.isoIsPullback _ _ h h').hom
    (f.restrictTotalDirectImageIsoOfIsPullback h).hom =
      f.restrictTotalDirectImageHom a (IsPullback.isoIsPullback_hom_snd _ _ h h')
        (IsPullback.isoIsPullback_hom_fst _ _ h h') := by
  rfl

/-- The comparison is ordinary open base change followed by transport through
the canonical isomorphism from the chosen pullback to the preimage. -/
@[reassoc]
lemma restrictTotalDirectImageIsoOfIsPullback_hom_app (K : DerivedCategory X.Modules) :
    let := HasDerivedCategory.standard (f ⁻¹ᵁ U).toScheme.Modules
    let h' := isPullback_morphismRestrict f U
    let a := (IsPullback.isoIsPullback _ _ h h').hom
    (f.restrictTotalDirectImageIsoOfIsPullback h).hom.app K =
      (f.restrictTotalDirectImageIso U).hom.app K ≫
        (f ∣_ U).totalDirectImage.map
          (a.derivedRestrictAdjunction.unit.app ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K)) ≫
        (f ∣_ U).totalDirectImage.map (a.totalDirectImage.map
          ((a.derivedRestrictComp (f ⁻¹ᵁ U).ι j
            (IsPullback.isoIsPullback_hom_snd _ _ h h')).hom.app K)) ≫
        (a.totalDirectImageCompIsoOfIsOpenImmersionOfEq (f ∣_ U)
          (IsPullback.isoIsPullback_hom_fst _ _ h h')).inv.app (j.derivedRestrict.obj K) := by
  simp

omit [HasDerivedCategory Y.Modules] [HasDerivedCategory U.toScheme.Modules] in
include h in
/-- Vanishing on a preimage can be checked in any Cartesian presentation of it. -/
theorem isZero_derivedRestrict_preimage_iff_of_isPullback
    [HasDerivedCategory.{w} (f ⁻¹ᵁ U).toScheme.Modules] (K : DerivedCategory X.Modules) :
    IsZero ((f ⁻¹ᵁ U).ι.derivedRestrict.obj K) ↔ IsZero (j.derivedRestrict.obj K) := by
  let h' := isPullback_morphismRestrict f U
  let a := (IsPullback.isoIsPullback _ _ h h').hom
  let e := a.derivedRestrictComp (f ⁻¹ᵁ U).ι j (IsPullback.isoIsPullback_hom_snd _ _ h h')
  rw [← (e.app K).isZero_iff]
  exact (a.derivedRestrict.isZero_obj_iff_of_isEquivalence _).symm

end AlgebraicGeometry.Scheme.Hom
