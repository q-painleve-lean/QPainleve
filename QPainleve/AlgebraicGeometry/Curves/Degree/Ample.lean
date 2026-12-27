/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Nef.Basic
public import TauCeti.AlgebraicGeometry.Curves.Degree.Ample

import QPainleve.AlgebraicGeometry.IntersectionNumber.CurveImage
import QPainleve.AlgebraicGeometry.LineBundle.Ample
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization

/-!
# Positive degree of ample classes on proper integral curves

An ample class has a positive power cut out by a nonempty effective Cartier divisor.
Its degree is the rank of the finite divisor, and degree is additive under tensor
product. This is the forward implication of
[Stacks Project, Lemma 33.44.14](https://stacks.math.columbia.edu/tag/0B5X).
-/

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple

variable {X : Scheme.{u}} {k : Type u} [Field k] {a : LineBundleClass X}

variable {C : Scheme.{u}}
  [C.Over (Spec (.of k))] [C.IsCurveOver k] [X.Over (Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))] in
/-- The degree of an ample class along a proper integral curve vanishes exactly when
its scheme-theoretic image is a point. -/
theorem intersectionNumber_eq_zero_iff_subsingleton_image
    (ha : a.IsAmple) (i : C ⟶ X) [i.IsOver (Spec (.of k))] :
    intersectionNumber k i a = 0 ↔ Subsingleton i.image := by
  refine ⟨fun h ↦ ?_, fun hi ↦ ?_⟩
  · by_contra hi
    have := i.isCurveOver_image_of_not_subsingleton (k := k) hi
    obtain ⟨n, hn, hdeg⟩ :=
      i.exists_pos_intersectionNumber_eq_mul_of_not_subsingleton_image (k := k) hi
    rw [hdeg] at h
    have hpos := ha.intersectionNumber_pos (k := k) i.imageι
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
    exact (mul_pos (Int.natCast_pos.mpr hn) hpos).ne' h
  · exact intersectionNumber_eq_zero_of_subsingleton_image k i hi a

end TauCeti.AlgebraicGeometry.LineBundleClass.IsAmple
