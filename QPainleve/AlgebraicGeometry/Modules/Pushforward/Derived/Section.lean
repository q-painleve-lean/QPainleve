/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Composition

/-! # Recovering complexes on the base along a section -/

public noncomputable section

open CategoryTheory CategoryTheory.Functor DerivedCategory AlgebraicGeometry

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
      Nonempty (K ≅ s.section_.totalDirectImage.obj (f.totalDirectImage.obj K)) := by
  constructor
  · rintro ⟨M, ⟨e⟩⟩
    exact ⟨e.symm ≪≫ s.section_.totalDirectImage.mapIso
      (((f.totalDirectImageSectionIso s).app M).symm ≪≫ f.totalDirectImage.mapIso e)⟩
  · rintro ⟨e⟩
    exact ⟨_, ⟨e.symm⟩⟩

end AlgebraicGeometry.Scheme.Hom
