/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Blowup.IdealSheaf
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over
public import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.IsoLocus
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

import QPainleve.AlgebraicGeometry.Blowup.Modification
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Castelnuovo
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Numerical.Basic
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.RegularContraction
import TauCeti.AlgebraicGeometry.IntersectionNumber.ExceptionalCurve.Surface
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic

/-!
# Smooth projective contractions of exceptional curves

An exceptional curve of the first kind on a smooth integral projective surface over
an algebraically closed field can be contracted to a point on a smooth projective
surface. The contraction exhibits the original surface as the blowup of that point.

The argument uses the completed-local-ring and blowup comparisons in the
[Stacks Project, Lemma 54.16.4](https://stacks.math.columbia.edu/tag/0C2L).
The projective case is [Lemma 54.16.9(1)](https://stacks.math.columbia.edu/tag/0C2N).
-/

public section

open CategoryTheory Limits TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind

variable {k : Type u} [Field k] {X : Scheme.{u}} {E : X.IdealSheafData}

attribute [local instance] MvPolynomial.gradedAlgebra

variable [IsAlgClosed k] [X.Over (Spec (.of k))] [IsIntegral X]
  [X.IsProjectiveOver k] [Smooth (X ↘ Spec (.of k))]

/-- Castelnuovo contraction of an exceptional curve on a smooth integral projective scheme
over an algebraically closed field. The target is a smooth integral projective surface.
Pullback identifies functions on every target open with those on its inverse image. The
exceptional curve is the scheme-theoretic fiber, and the contraction is the blowup of the point. -/
theorem exists_smooth_projective_contraction (hE : E.IsExceptionalCurveOfFirstKind) :
    ∃ (Z : Scheme.{u}) (t : Z ⟶ Spec (.of k)) (f : X ⟶ Z) (p : Z),
      letI : Z.Over (Spec (.of k)) := ⟨t⟩
      IsIntegral Z ∧ Z.IsProjectiveOver k ∧ SmoothOfRelativeDimension 2 t ∧
        f.IsOver (Spec (.of k)) ∧ IsModification f ∧ IsClosed ({p} : Set Z) ∧ f.centre = {p} ∧
        (Z.fromSpecResidueField p).ker.comap f = E ∧ (∀ U : Z.Opens, IsIso (f.app U)) ∧
        ∃ e : X ≅ (Z.fromSpecResidueField p).ker.blowup,
          e.hom ≫ (Z.fromSpecResidueField p).ker.blowupToBase = f := by
  have : IsRegular X := IsRegular.of_smooth (X ↘ Spec (.of k))
  obtain ⟨a₀, ha⟩ := Scheme.IsProjectiveOver.exists_isAmple k X
  let a := LineBundleClass.mk a₀
  obtain ⟨Z, f, t, p, hf, hproj, hft, hp, hc, hF, -, -⟩ :=
    hE.exists_contraction_of_isAmple (X ↘ Spec (.of k)) ha
  let : Z.Over (Spec (.of k)) := ⟨t⟩
  let : Z.IsProjectiveOver k := hproj
  have : f.IsOver (Spec (.of k)) := ⟨hft⟩
  have : LocallyOfFiniteType t := inferInstanceAs (LocallyOfFiniteType (Z ↘ Spec (.of k)))
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian t
  have : IsIntegral Z := f.isIntegral_of_isSchemeTheoreticallyDominant
  have : IsProper (E.subscheme ↘ Spec (.of k)) :=
    inferInstanceAs (IsProper (E.subschemeι ≫ X ↘ Spec (.of k)))
  obtain ⟨e, _⟩ := hE.exists_iso_projectiveLine (k := k)
  have : e.symm.hom.IsOver (Spec (.of k)) := inferInstanceAs (e.inv.IsOver (Spec (.of k)))
  have hdim : SmoothOfRelativeDimension 2 (Z ↘ Spec (.of k)) :=
    smoothOfRelativeDimension_two_of_isContraction_minusOneCurve k hE f hc hF e.symm
  let e := isoBlowupOfIsContraction hE f hc hF
  have he : e.hom ≫ (Z.fromSpecResidueField p).ker.blowupToBase = f :=
    isoBlowupOfIsContraction_hom_comp hE f hc hF
  have : SmoothOfRelativeDimension 2 t := hdim
  have : Nontrivial Z := t.nontrivial_of_smoothOfRelativeDimension (n := 2) two_ne_zero
  have : IsModification (Z.fromSpecResidueField p).ker.blowupToBase :=
    isModification_blowupToBase_of_closedPoint _ hp rfl
  have hmod : IsModification (e.hom ≫ (Z.fromSpecResidueField p).ker.blowupToBase) :=
    inferInstance
  rw [he] at hmod
  exact ⟨Z, t, f, p, inferInstance, hproj, hdim, inferInstance, hmod, hp, hc, hF,
    fun U ↦ IsContraction.isIso_app U, e, he⟩

end AlgebraicGeometry.Scheme.IdealSheafData.IsExceptionalCurveOfFirstKind
