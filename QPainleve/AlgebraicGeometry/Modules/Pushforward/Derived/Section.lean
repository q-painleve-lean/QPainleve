/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.ClosedEmbedding
import TauCeti.CategoryTheory.Equivalence.EssImage

/-! # Recovering complexes on the base along a section -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry

universe u v w

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules]
    [HasDerivedCategory.{w} S.Modules] (f : X ⟶ S) (s : SplitEpi f)

/-- The total direct image along a section is split by the total direct image
along the structure morphism. The section need not be closed. -/
def totalDirectImageSectionIso :
    s.section_.totalDirectImage ⋙ f.totalDirectImage ≅ 𝟭 (DerivedCategory S.Modules) :=
  (totalDirectImageCompIso s.section_ f).symm ≪≫
    s.id.totalDirectImageCongr ≪≫ totalDirectImageIdIso S

/-- On the composite, recovery uses the composition comparison followed by
the canonical identification for the identity. -/
@[reassoc]
theorem totalDirectImageSectionIso_hom_app (K : DerivedCategory S.Modules) :
    (f.totalDirectImageSectionIso s).hom.app K =
      (totalDirectImageCompIso s.section_ f).inv.app K ≫
        s.id.totalDirectImageCongr.hom.app K ≫
        (totalDirectImageIdIso S).hom.app K := by
  simp [totalDirectImageSectionIso]

/-- For an arbitrary complex on the base, the two maps from termwise to derived
pushforward followed by section recovery give the ordinary section isomorphism
applied in every degree. -/
@[reassoc (attr := simp)]
theorem totalDirectImageSectionIso_hom_app_fac (K : CochainComplex S.Modules ℤ) :
    (pushforward f).rightDerivedFunctorUnit.app
        (((pushforward s.section_).mapHomologicalComplex (.up ℤ)).obj K) ≫
      f.totalDirectImage.map ((pushforward s.section_).rightDerivedFunctorUnit.app K) ≫
        (f.totalDirectImageSectionIso s).hom.app (Q.obj K) =
      Q.map ((mapHomologicalComplexCompIso (f.pushforwardSectionIso s) (.up ℤ) ≪≫
        mapHomologicalComplexIdIso S.Modules (.up ℤ)).hom.app K) := by
  let e := mapHomologicalComplexCompIso (pushforwardComp s.section_ f) (.up ℤ)
  have h := totalDirectImageCompIso_hom_app_Q_fac s.section_ f K
  have hc := congrArg (Q.map (e.hom.app K) ≫ ·) h
  rw [← Category.assoc _ (Q.map (e.inv.app K)), ← Q.map_comp, Iso.hom_inv_id_app,
    map_id, Category.id_comp] at hc
  rw [← Category.assoc, ← hc, totalDirectImageSectionIso_hom_app, Category.assoc,
    Category.assoc, Iso.hom_inv_id_app_assoc, Eq.totalDirectImageCongr_hom_app_fac_assoc,
    CochainComplex.totalDirectImageIdIso_hom_app_fac, ← Q.map_comp, ← Q.map_comp]
  refine congrArg Q.map ?_
  ext n : 1
  simp only [e, HomologicalComplex.comp_f, Iso.trans_hom, NatTrans.comp_app,
    mapHomologicalComplexCompIso_hom_app_f, NatIso.mapHomologicalComplex_hom_app_f,
    mapHomologicalComplexIdIso_hom_app_f, pushforwardSectionIso_hom_app]
  exact ((Category.assoc _ _ _).trans (Category.assoc _ _ _)).symm

/-- Every presentation along a section can use the total direct image of the
given complex as its coefficient. -/
theorem mem_essImage_totalDirectImage_section_iff (K : DerivedCategory X.Modules) :
    s.section_.totalDirectImage.essImage K ↔
      Nonempty (K ≅ s.section_.totalDirectImage.obj (f.totalDirectImage.obj K)) :=
  (s.section_.totalDirectImage.essImage_iff_nonempty_iso_of_compIso
    (f.totalDirectImageSectionIso s) K).trans (Iso.nonempty_iso_symm _ _)

/-- If a complex pushes forward to a given module in degree `n`, membership in
the essential image of any closed section is equivalent to the corresponding
ordinary section presentation. No assumption on the support of the complex is needed. -/
theorem mem_essImage_totalDirectImage_section_iff_of_iso_singleFunctor
    (n : ℤ) (K : DerivedCategory X.Modules) {M : S.Modules}
    (e : f.totalDirectImage.obj K ≅ (singleFunctor _ n).obj M)
    (s : SplitEpi f) [IsClosedImmersion s.section_] :
    s.section_.totalDirectImage.essImage K ↔
      Nonempty (K ≅ (singleFunctor X.Modules n).obj ((pushforward s.section_).obj M)) := by
  let G := pushforward s.section_
  let a := s.section_.totalDirectImage.mapIso e ≪≫
    G.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫ (G.mapDerivedCategorySingleFunctor n).app _
  rw [f.mem_essImage_totalDirectImage_section_iff]
  exact (Iso.isoCongrRight a).nonempty_congr

end AlgebraicGeometry.Scheme.Hom
