/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Ramification
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Ramification
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Basic
import QPainleve.AlgebraicGeometry.IdealSheaf.Image.Cokernel

/-!
# Ramification ideals and canonical bundles

For a morphism between smooth schemes of the same relative dimension, the ramification
ideal is the ideal of the induced map on top differential forms. If the ramification
ideal is effective Cartier, its dual twists the pullback of the target canonical
bundle into the source canonical bundle.

The construction uses Tau Ceti's `cotangentMap`, `differentialForms` and exterior power
pullback comparison. It extends the invertible-differentials comparison in Tau Ceti's
`ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit` to equal relative dimension.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory TauCeti.AlgebraicGeometry

namespace QPainleve

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}}
  [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

variable (n : ℕ) [SmoothOfRelativeDimension n (X ↘ Spec (.of R))]
  [SmoothOfRelativeDimension n (Y ↘ Spec (.of R))]

/-- The pullback on top forms is injective if its ramification ideal is effective Cartier. -/
theorem mono_topDifferentialFormsMap_of_ramification {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier) :
    letI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ramificationIdealSheaf R f = J → Mono (f.canonicalBundleMap R n).hom := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hram
  let L := (InvertibleSheaf.pullback f).obj (Scheme.canonicalBundle R Y n)
  let K := Scheme.canonicalBundle R X n
  let d := (f.canonicalBundleMap R n).hom
  let φ := InvertibleSheaf.twistedToUnit L K d
  have himage :=
    (ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n).symm.trans
      hram
  have : IsIso φ.toImageIdealSheaf :=
    φ.isIso_toImageIdealSheaf_of_isEffectiveCartier (himage.symm ▸ hJ)
  have hmono : Mono φ := by
    rw [← φ.toImageIdealSheaf_ι]
    infer_instance
  exact (InvertibleSheaf.mono_twistedToUnit_iff L K d).mp hmono

/-- The cokernel of the pullback on top forms is the restriction of the source canonical
bundle to the effective Cartier ramification subscheme, viewed on the source. -/
def cokernelTopDifferentialFormsMapIso {J : X.IdealSheafData}
    (hJ : J.IsEffectiveCartier) :
    letI := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
    ramificationIdealSheaf R f = J →
      (cokernel (C := X.Modules) (f.canonicalBundleMap R n).hom ≅
        (Scheme.canonicalBundle R X n).obj ⊗ J.pushforwardSubscheme) := by
  have := SmoothOfRelativeDimension.smooth n (X ↘ Spec (.of R))
  intro hram
  let L := (InvertibleSheaf.pullback f).obj (Scheme.canonicalBundle R Y n)
  let K := Scheme.canonicalBundle R X n
  let d := (f.canonicalBundleMap R n).hom
  have himage :=
    (ramificationIdealSheaf_eq_imageIdealSheaf_twistedToUnit_canonicalBundleMap R f n).symm.trans
      hram
  have : Mono d := mono_topDifferentialFormsMap_of_ramification R f n hJ hram
  exact InvertibleSheaf.cokernelIsoTensorPushforwardImageIdeal L K d ≪≫
    eqToIso (congrArg (fun I : X.IdealSheafData ↦ K.obj ⊗ I.pushforwardSubscheme) himage)

end

end QPainleve
