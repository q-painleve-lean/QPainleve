/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.CategoryTheory.Triangulated.TStructure.Homology.Shift
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import QPainleve.CategoryTheory.Triangulated.Homology.ShortExact

/-! # Short exact cohomology sequences of truncation triangles -/

public noncomputable section

namespace CategoryTheory

open Limits Pretriangulated

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ i : ℤ, (shiftFunctor D i).Additive] [Pretriangulated D]

namespace Triangulated.TStructure

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ i : ℤ, (shiftFunctor C i).Additive] [Pretriangulated C]
  (v : TStructure C) (t : TStructure D) (F : C ⥤ D)

/-- The short complex obtained by applying degree-`k` cohomology after `F` to the
truncation triangle at `n`, functorially in the original object. The three objects
are exposed so the projection maps have the indicated cohomology objects as their
definitional sources and targets. -/
@[expose, simps!]
def homologyTruncationShortComplex [F.PreservesZeroMorphisms] (n k : ℤ) :
    C ⥤ ShortComplex t.heart.FullSubcategory :=
  (ShortComplex.functorEquivalence C C).functor.obj
    (ShortComplex.mk _ _ (v.truncLTι_comp_truncGEπ n)) ⋙
      (F ⋙ t.homologyZero.shift k).mapShortComplex

/-- If the lower and upper truncations map to objects concentrated respectively at or
below and at or above degree `k`, their cohomology in that degree forms a short exact
sequence with the cohomology of the image of the original object. -/
theorem homologyTruncationShortComplex_shortExact [IsTriangulated D]
    [F.CommShift ℤ] [F.IsTriangulated]
    (n k : ℤ) (X : C) (hLT : t.IsLE (F.obj ((v.truncLT n).obj X)) k)
    (hGE : t.IsGE (F.obj ((v.truncGE n).obj X)) k) :
    ((v.homologyTruncationShortComplex t F n k).obj X).ShortExact :=
  t.homologyZero.homologySequence_shortExact_of_isZero _
    (F.map_distinguished _ (v.triangleLTGE_distinguished n X)) k
    (t.isZero_homologyZero_shift_obj_of_isGE (F.obj ((v.truncGE n).obj X)) k (k - 1) (by lia))
    (t.isZero_homologyZero_shift_obj_of_isLE (F.obj ((v.truncLT n).obj X)) k (k + 1) (by lia))

end Triangulated.TStructure

end CategoryTheory
