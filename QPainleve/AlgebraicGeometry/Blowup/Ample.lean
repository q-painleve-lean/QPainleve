/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Exceptional.Class
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import TauCeti.AlgebraicGeometry.Blowup.Ample

/-!
# Ample twists on a blowup

The inverse of the exceptional divisor class is relatively ample on a quasi-compact blowup.
This is Tau Ceti's `isRelativelyAmple_comap_blowupToBase_iff`. Thus the pullback of
a sufficiently large ample power, tensored with the exceptional ideal, is ample. In additive
Picard notation this is the class `n • π*H - E`.

See [Stacks Project, Lemma 31.33.13](https://stacks.math.columbia.edu/tag/02NS).
-/

public section

open AlgebraicGeometry CategoryTheory Filter TopologicalSpace
open TauCeti.AlgebraicGeometry reesAlgebra

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} (I : X.IdealSheafData) [QuasiCompact I.blowupToBase]

/-- The ideal of the exceptional divisor is relatively ample on a quasi-compact blowup. -/
theorem isRelativelyAmple_inv_blowupExceptionalClass :
    (I.blowupExceptionalClass⁻¹).IsRelativelyAmple I.blowupToBase := by
  simpa only [blowupExceptionalClass_def, inv_inv] using
    I.isRelativelyAmple_comap_blowupToBase_iff.mpr inferInstance

/-- If `H` is ample on the base of a quasi-compact blowup, then `n • π*H - E` is ample
for every sufficiently large `n`. The exceptional class is that of the actual inverse image
of the center. -/
theorem eventually_isAmple_pullback_pow_mul_inv_blowupExceptionalClass
    {H : LineBundleClass X} (hH : H.IsAmple) :
    ∀ᶠ n : ℕ in atTop,
      (LineBundleClass.pullback I.blowupToBase H ^ n * I.blowupExceptionalClass⁻¹).IsAmple := by
  simpa only [mul_comm] using
    I.isRelativelyAmple_inv_blowupExceptionalClass.eventually_isAmple_mul_pullback_pow hH

end AlgebraicGeometry.Scheme.IdealSheafData
