/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition
public import TauCeti.AlgebraicGeometry.Modules.ClosedImmersion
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
    eqToIso (congrArg (fun p : S ⟶ S ↦ p.totalDirectImage) s.id) ≪≫ totalDirectImageIdIso S

/-- On the composite, recovery uses the composition comparison followed by
the canonical identification for the identity. -/
@[reassoc]
theorem totalDirectImageSectionIso_hom_app (K : DerivedCategory S.Modules) :
    (f.totalDirectImageSectionIso s).hom.app K =
      (totalDirectImageCompIso s.section_ f).inv.app K ≫
        eqToHom (congrArg (fun p : S ⟶ S ↦ p.totalDirectImage.obj K) s.id) ≫
        (totalDirectImageIdIso S).hom.app K := by
  simp [totalDirectImageSectionIso]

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
