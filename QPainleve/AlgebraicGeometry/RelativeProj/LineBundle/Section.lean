/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.RelativeProj.LineBundle.Basic

import TauCeti.AlgebraicGeometry.ProjectiveBundle.UniversalProperty

/-!
# Recovering a section of a projective bundle from its line quotient

A section of a projective bundle is recovered from the restriction of the tautological
quotient to that section. This is the section case of the quotient description of
projective bundles in [Stacks, Section 27.21][Stacks], from Tau Ceti's universal property
`projectiveBundle.eq_of_quotientOfMap_iso`.

[Stacks]: https://stacks.math.columbia.edu/tag/01OA
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry.ProjectiveBundles projectiveBundle

universe u

namespace TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank

variable {X : Scheme.{u}} {F : QuasicoherentSheaf X}

local notation "A" =>
  ObjectProperty.FullSubcategory.obj (Functor.obj (gradedSymmetricAlgebra X) F)
local notation "L[" E "]" =>
  Functor.obj (FiniteLocallyFreeSheaf.toQuasicoherent X) (ObjectProperty.FullSubcategory.obj E)

private theorem exists_sectionOfQuotient_eq (L : InvertibleSheaf X)
    (s : X ⟶ projectiveBundle X F.obj)
    (hs : s ≫ projection X F.obj = 𝟙 X)
    (e : (Scheme.Modules.pullback s).obj (twistingSheaf X F.obj 1).obj ≅ L.obj) :
    ∃ q : F.obj ⟶ L.obj, ∃ _ : Epi q, sectionOfQuotient L q = s := by
  let i := (Scheme.Modules.pullbackId X).app F.obj
  let q : F.obj ⟶ L.obj := i.inv ≫ quotientOfMap F hs ≫ e.hom
  have hq : Epi q := by
    have : Epi (quotientOfMap F hs) := inferInstance
    change Epi (i.inv ≫ _ ≫ e.hom)
    infer_instance
  refine ⟨q, hq, eq_of_quotientOfMap_iso F (sectionOfQuotient_projection L q) hs
    (sectionOfQuotientTwistIso L q ≪≫ e.symm) ?_⟩
  have h : i.inv ≫ quotientOfMap F (sectionOfQuotient_projection L q) ≫
      (sectionOfQuotientTwistIso L q).hom = i.inv ≫ quotientOfMap F hs ≫ e.hom := by
    refine Eq.trans ?_ (pullback_universalQuotient_sectionOfQuotient L q)
    refine Eq.trans ?_ (congrArg (· ≫ _) (Scheme.Modules.pullbackCompIsoId_inv_app
      (sectionOfQuotient_projection L q) F.obj)).symm
    simp only [quotientOfMap_def, i]
    exact (by intros; simp only [Category.assoc] : ∀ {M B C D E G : X.Modules} (a : M ⟶ B)
      (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E) (e : E ⟶ G),
        a ≫ (b ≫ c ≫ d) ≫ e = (a ≫ b ≫ c) ≫ d ≫ e) _ _ _ _ _
  have h' := (cancel_epi i.inv).mp h
  have h'' := congrArg (· ≫ e.inv) h'
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h''
  exact h''

/-- A section is induced by a line quotient with any target line bundle identified
with the pullback of the tautological twist along that section. -/
theorem exists_relativeProjLineQuotient_of_section (E : FixedRank X 1)
    (s : X ⟶ (A).relativeProj) (hs : s ≫ (A).relativeProjToBase = 𝟙 X)
    (e : (Scheme.Modules.pullback s).obj ((A).relativeProjTwistingSheaf 1) ≅ E.obj.obj) :
    ∃ q : F ⟶ L[E], ∃ hq : Epi q.hom,
      letI := hq
      E.relativeProjSectionOfQuotient q = s := by
  obtain ⟨q, hq, h⟩ := exists_sectionOfQuotient_eq (F := F) ⟨E.obj.obj, inferInstance⟩ s hs e
  exact ⟨ObjectProperty.homMk (C := X.Modules) q, hq,
    (@relativeProjSectionOfQuotient_def _ E F (ObjectProperty.homMk (C := X.Modules) q) hq).trans h⟩

end TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank
