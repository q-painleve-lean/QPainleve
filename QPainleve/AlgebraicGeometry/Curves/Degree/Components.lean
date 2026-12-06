/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Ample

public import QPainleve.AlgebraicGeometry.Curves.Degree.Ample
public import TauCeti.AlgebraicGeometry.Curves.Degree.Criterion
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Over

import Mathlib.AlgebraicGeometry.Artinian
import QPainleve.AlgebraicGeometry.Cohomology.ClosedCover
import QPainleve.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

/-!
# The degree criterion on projective schemes of dimension at most one

Positive degree on integral curves characterizes ampleness on projective schemes of dimension
at most one, including reducible and nonreduced schemes. In particular, positivity on the curves
of a projective surface gives ampleness on any effective Cartier divisor in the surface.

See the [Stacks Project, Lemma 33.44.15](https://stacks.math.columbia.edu/tag/0B5Y) for the
componentwise degree criterion and [Debarre, *Introduction to Mori Theory*, Theorem 4.1]
(https://perso.imj-prg.fr/wp-content/uploads/debarre-pub/M22.pdf) for its use in Nakai–Moishezon.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier

/-- A class positive on every integral closed curve of a projective scheme of dimension at
most two restricts to an ample class on every effective Cartier divisor. -/
theorem isAmple_pullback_of_intersectionNumber_pos
    {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hX : topologicalKrullDim X ≤ 2)
    (a : LineBundleClass X)
    (ha : ∀ {C : Scheme.{u}} [C.Over (Spec (.of k))] [C.IsCurveOver k]
      (i : C ⟶ X) [IsClosedImmersion i], C ↘ Spec (.of k) = i ≫ X ↘ Spec (.of k) →
        0 < LineBundleClass.intersectionNumber k i a) :
    (LineBundleClass.pullback I.subschemeι a).IsAmple := by
  refine hI.isAmple_pullback_subschemeι_of_intersectionNumber_pos (k := k) hX a ?_
  intro C _ _ _ i _ hi hdim
  have : C.IsCurveOver k := ⟨hdim⟩
  exact ha i hi

end AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier
