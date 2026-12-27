/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Pushforward.EvaluationBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Flat.StructureSheaf

/-!
# Evaluation on the relative projective line

The structure map has no additional relative functions after arbitrary
change of base. This allows fiberwise triviality and the comparison on
sections to be used in the evaluation criterion, including over bases
with nilpotents.
-/

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {X S : Scheme.{u}}
    {i : X ⟶ projectiveLine R} {p : X ⟶ S} {h : S ⟶ Spec (.of R)}
    (H : IsPullback i p (projectiveLine R ↘ Spec (.of R)) h)

include H

/-- After an arbitrary affine change of base the only global functions on the
projective line come from the base. -/
theorem isIso_appTop_of_isPullback [IsAffine S] : IsIso p.appTop := by
  let e := S.isoSpec
  have H' : IsPullback i (p ≫ e.hom) (projectiveLine R ↘ Spec (.of R)) (e.inv ≫ h) :=
    H.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)
  have Ha := (isPullback_baseChangeProjection_of_spec R (e.inv ≫ h)).flip
  let j := Ha.isoIsPullback _ _ H'
  have hj : j.hom ≫ p ≫ e.hom = (projectiveLine Γ(S, ⊤) ↘ Spec (.of Γ(S, ⊤))) :=
    Ha.isoIsPullback_hom_snd _ _ H'
  have : IsIso ((p ≫ e.hom).appTop ≫ j.hom.appTop) := by
    rw [← Scheme.Hom.comp_appTop, hj]
    exact isIso_appTop_over Γ(S, ⊤)
  have : IsIso j.hom.appTop := Scheme.Γ.map_isIso j.hom.op
  have hc : IsIso (p ≫ e.hom).appTop := IsIso.of_isIso_comp_right _ j.hom.appTop
  rw [Scheme.Hom.comp_appTop] at hc
  have : IsIso e.hom.appTop := Scheme.Γ.map_isIso e.hom.op
  exact IsIso.of_isIso_comp_left e.hom.appTop p.appTop

/-- Universally over a commutative ring the direct image of the structure
sheaf on the projective line is the structure sheaf, on all opens. -/
theorem isIso_app_of_isPullback (U : S.Opens) : IsIso (p.app U) := by
  refine p.isIso_app_of_isBasis (B := fun V : S.affineOpens ↦ V.val)
    (by simpa using S.isBasis_affineOpens) (fun V ↦ ?_) U
  have : IsAffine V.val.toScheme := V.property
  have ht := isIso_appTop_of_isPullback ((isPullback_morphismRestrict p V.val).flip.paste_horiz H)
  rw [Scheme.Hom.appTop, morphismRestrict_app'] at ht
  rw [← Scheme.Hom.appLE_eq_app]
  exact (p.appLE_congr _ V.val.ι_image_top
    ((image_morphismRestrict_preimage p V.val ⊤).trans (congrArg _ V.val.ι_image_top))
    (fun {_ _} a ↦ IsIso a)).mp ht

/-- A bundle trivial on the residue fibers of a relative projective line is
recovered by evaluation from its finite locally free direct image, if the
comparison on sections is invertible there. No rank formula is required. -/
theorem isIso_counit_of_isIso_fiberBaseChange
    (E : FiniteLocallyFreeSheaf X)
    (hP : isFiniteLocallyFree S ((pushforward p).obj E.obj))
    (hb : ∀ s : S, IsIso ((pushforwardBaseChange (p.fiberCommSq s)).app E.obj))
    (ht : ∀ s : S, ∃ V : FiniteLocallyFreeSheaf (Spec (S.residueField s)),
      Nonempty ((pullback (p.fiberToSpecResidueField s)).obj V.obj ≅
        (pullback (p.fiberι s)).obj E.obj)) :
    IsIso ((pullbackPushforwardAdjunction p).counit.app E.obj) := by
  apply Scheme.Modules.isIso_counit_of_isIso_fiberBaseChange p E hP hb _ ht
  intro s U
  have hs : IsPullback (p.fiberι s) (p.fiberToSpecResidueField s) p (S.fromSpecResidueField s) :=
    IsPullback.of_hasPullback p (S.fromSpecResidueField s)
  exact isIso_app_of_isPullback (hs.paste_horiz H) U

/-- On a projective line the canonical comparison on sections is invertible
after every change of base as soon as evaluation recovers the bundle and its
direct image is finite locally free. -/
theorem isIso_pushforwardBaseChange_of_isIso_counit
    {X' S' : Scheme.{u}} {p' : X' ⟶ S'} {j : X' ⟶ X} {q : S' ⟶ S}
    (w : IsPullback j p' p q) (M : X.Modules)
    (hP : isFiniteLocallyFree S ((pushforward p).obj M))
    (he : IsIso ((pullbackPushforwardAdjunction p).counit.app M)) :
    IsIso ((pushforwardBaseChange w.toCommSq).app M) :=
  isIso_pushforwardBaseChange_app_of_isIso_counit p w.toCommSq M hP he
    (isIso_app_of_isPullback (w.paste_horiz H))

end TauCeti.AlgebraicGeometry.projectiveLine
