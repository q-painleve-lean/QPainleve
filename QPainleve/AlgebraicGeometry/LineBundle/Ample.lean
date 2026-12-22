/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.CartierDivisor.Factorial
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import QPainleve.AlgebraicGeometry.CartierDivisor.ZeroDivisor
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Ample

/-!
# Positive powers of ample line bundles

A projective scheme over an affine base has an ample line bundle.

On a positive-dimensional proper integral scheme over a field, some positive power of
an ample class is the class of a nonempty effective Cartier divisor. This uses the
affine nonvanishing locus argument of
[Stacks Project, Lemma 33.44.14](https://stacks.math.columbia.edu/tag/0B5X).
On a locally factorial Noetherian scheme the corresponding Weil divisor is effective
and nonzero.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple

variable {X : Scheme.{u}}

/-- On a positive-dimensional proper integral scheme over a field, a positive power of
an ample line-bundle class is represented by a nonempty effective Cartier divisor. -/
theorem exists_effectiveCartier_pow_ne_top {k : Type u} [Field k] {a : LineBundleClass X}
    (ha : a.IsAmple) (f : X ⟶ Spec (.of k)) [IsProper f] [IsIntegral X]
    (hX : 0 < topologicalKrullDim X) :
    ∃ (n : ℕ) (_ : 0 < n) (I : X.IdealSheafData) (hI : I.IsEffectiveCartier),
      I ≠ ⊤ ∧ (LineBundleClass.mk hI.toInvertibleSheaf)⁻¹ = a ^ n := by
  obtain ⟨n, hn, L, hL, s, hx, hAffine⟩ :=
    ha.exists_isAffineOpen_nonvanishingLocus (genericPoint X)
  have hs : s ≠ 0 := by
    intro hz
    simp [hz, Scheme.Modules.nonvanishingLocus_zero] at hx
  let I := L.zeroIdealSheaf s
  let hI := L.isEffectiveCartier_zeroIdealSheaf hs
  refine ⟨n, hn, I, hI, ?_, ?_⟩
  · intro htop
    have hsupport : (L.zeroIdealSheaf s).support = ⊥ :=
      (Scheme.IdealSheafData.support_eq_bot_iff _).mpr htop
    have hU : L.obj.nonvanishingLocus s = ⊤ := by
      apply top_unique
      intro y _
      exact (L.notMem_support_zeroIdealSheaf_iff s y).symm.mpr (by
        rw [hsupport]
        exact Set.notMem_empty y)
    have : IsAffine (↑(⊤ : X.Opens)) := hU ▸ hAffine
    have : IsAffine X := IsAffine.of_isIso X.topIso.inv
    have : IsFinite f := IsFinite.iff_isProper_and_isAffineHom.mpr ⟨inferInstance, inferInstance⟩
    exact (not_le_of_gt hX) ((relativeDimensionLE_iff_of_field f).mp
      (inferInstance : RelativeDimensionLE 0 f))
  · let hD := L.isEffective_zeroDivisor hs
    have hEq := (hD.isEffectiveCartier_idealSheaf.toCartierDivisor_eq_iff hI).mpr
      (L.idealSheaf_zeroDivisor hs)
    rw [← hI.toLineBundleClass_toCartierDivisor, ← hEq, hD.toCartierDivisor_idealSheaf,
      L.toLineBundleClass_zeroDivisor hs, hL]

open Scheme.IdealSheafData in
/-- On a positive-dimensional proper locally factorial integral scheme over a field,
some positive power of an ample class is represented by a nonzero effective Weil divisor. -/
theorem exists_effectiveWeilDivisor_pow_eq {k : Type u} [Field k] {X : Scheme.{u}}
    [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)] {a : LineBundleClass X}
    (ha : a.IsAmple) (f : X ⟶ Spec (.of k)) [IsProper f] (hX : 0 < topologicalKrullDim X) :
    ∃ (n : ℕ) (D : SchemeWeilDivisor X), 0 < n ∧ 0 ≤ D ∧ D ≠ 0 ∧
      (Scheme.CartierDivisor.weilToLineBundleClassHom X D).toMul = a ^ n := by
  have : IsNormalScheme X := IsNormalScheme.of_uniqueFactorizationMonoid_stalk
  obtain ⟨n, hn, I, hI, hne, hclass⟩ := ha.exists_effectiveCartier_pow_ne_top f hX
  let D := hI.toCartierDivisor
  refine ⟨n, D.toWeilDivisor, hn,
    (Scheme.CartierDivisor.isEffective_iff_toWeilDivisor_nonneg D).mp
      hI.isEffective_toCartierDivisor, ?_, ?_⟩
  · intro hz
    have hzero := Scheme.CartierDivisor.toWeilDivisor_eq_zero_iff.mp hz
    exact hne ((hI.toCartierDivisor_eq_iff (isEffectiveCartier_top X)).mp
      (hzero.trans IsEffectiveCartier.toCartierDivisor_top.symm))
  · rw [Scheme.CartierDivisor.weilToLineBundleClassHom_toWeilDivisor, toMul_ofMul]
    exact hI.toLineBundleClass_toCartierDivisor.trans hclass

end TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple

namespace AlgebraicGeometry.Scheme

/-- A scheme projective over an affine base has an ample line bundle class. -/
theorem exists_isAmple_of_isProjectiveOver (X : Scheme.{u}) (R : Type u) [CommRing R]
    [X.Over (Spec (.of R))] [X.IsProjectiveOver R] :
    ∃ A : LineBundleClass X, A.IsAmple :=
  (IsProjectiveOver.exists_isAmple R X).imp' _ fun _ ↦ id

end AlgebraicGeometry.Scheme
