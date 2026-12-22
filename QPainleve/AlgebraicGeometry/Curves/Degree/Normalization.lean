/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Normalization.Modification
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-!
# Euler degree and normalization of integral curves

The Euler degree of a line bundle on an integral proper curve can be computed on its
normalization. This is the rank-one case of Tau Ceti's
`FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_pullback_of_isModification_of_isCurveOver`.

## References

* The Stacks Project, Lemma 33.44.4 (tag 0AYU), birational invariance of degree.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry FiniteLocallyFreeSheaf.FixedRank

/-- Pullback to the normalization preserves the Euler degree of a line bundle on a proper
integral curve over a field. -/
theorem eulerDegree_pullback_normalization (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] (L : InvertibleSheaf Y) :
    let ν := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
    letI : (Y.fromSpecStalk (genericPoint Y)).normalization.Over (Spec (.of k)) :=
      ⟨ν ≫ Y ↘ Spec (.of k)⟩
    ((pullback ν).obj L).eulerDegree k = L.eulerDegree k := by
  intro ν
  let : (Y.fromSpecStalk (genericPoint Y)).normalization.Over (Spec (.of k)) :=
    ⟨ν ≫ Y ↘ Spec (.of k)⟩
  let : ν.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (Y ↘ Spec (.of k))
  have h := vectorBundleDegree_pullback_of_isModification_of_isCurveOver k ν
    ((toFixedRankOne Y).obj L)
  rw [vectorBundleDegree_toFixedRankOne_obj] at h
  rw [← h, ← vectorBundleDegree_toFixedRankOne_obj]
  exact vectorBundleDegree_congr k (eqToIso (by
    simp only [toFixedRankOne_obj_obj, FiniteLocallyFreeSheaf.FixedRank.pullback_obj_obj,
      pullback_toFiniteLocallyFree_obj_obj, ObjectProperty.ιOfLE_obj_obj]))

end TauCeti.AlgebraicGeometry.InvertibleSheaf

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

/-- The degree of a line-bundle class on a proper integral curve can be computed on its
normalization. -/
@[simp]
theorem eulerDegree_pullback_normalization (k : Type u) [Field k]
    {Y : Scheme.{u}} [Y.Over (Spec (.of k))] [Y.IsCurveOver k] (a : LineBundleClass Y) :
    let ν := (Y.fromSpecStalk (genericPoint Y)).fromNormalization
    letI : (Y.fromSpecStalk (genericPoint Y)).normalization.Over (Spec (.of k)) :=
      ⟨ν ≫ Y ↘ Spec (.of k)⟩
    eulerDegree k (pullback ν a) = eulerDegree k a := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  dsimp only
  rw [pullback_mk, eulerDegree_mk, eulerDegree_mk]
  exact InvertibleSheaf.eulerDegree_pullback_normalization k L

end TauCeti.AlgebraicGeometry.LineBundleClass
