/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-! # Additivity of Euler degree on proper schemes of dimension at most one -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open FiniteLocallyFreeSheaf.FixedRank

universe u

namespace TauCeti.AlgebraicGeometry.LineBundleClass

/-- Euler degree is additive under tensor product even on reducible and
nonreduced curves, by the rank-one case of the vector bundle twist formula. -/
@[simp] theorem eulerDegree_mul_of_topologicalKrullDim_le_one (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (hd : topologicalKrullDim X ≤ 1) (a b : LineBundleClass X) :
    eulerDegree k (a * b) = eulerDegree k a + eulerDegree k b := by
  obtain ⟨P, rfl⟩ := mk_surjective a
  obtain ⟨Q, rfl⟩ := mk_surjective b
  have htens := vectorBundleDegree_twist k hd ((InvertibleSheaf.toFixedRankOne _).obj P) Q
  rw [Nat.cast_one, one_mul, vectorBundleDegree_toFixedRankOne_obj,
    vectorBundleDegree_eq_eulerDegree_toInvertible] at htens
  rw [← mk_tensorProduct, eulerDegree_mk, eulerDegree_mk, eulerDegree_mk]
  refine Eq.trans ?_ htens
  apply InvertibleSheaf.eulerDegree_congr
  rw [toInvertible_obj_obj,
    twist_obj_obj, InvertibleSheaf.toFixedRankOne_obj_obj,
    ObjectProperty.ιOfLE_obj_obj]
  exact P.tensorProductObjIso Q

/-- Intersection with a line is additive when the ideal classes of two
Cartier divisors multiply to the ideal class of a third. -/
theorem intersectionNumber_eq_add_of_mk_eq_mul (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {I J K : X.IdealSheafData} (hI : I.IsEffectiveCartier) (hJ : J.IsEffectiveCartier)
    (hK : K.IsEffectiveCartier) [I.subscheme.IsProjectiveOver k]
    [J.subscheme.IsProjectiveOver k] [K.subscheme.IsProjectiveOver k]
    (di : topologicalKrullDim I.subscheme ≤ 1) (dj : topologicalKrullDim J.subscheme ≤ 1)
    (dk : topologicalKrullDim K.subscheme ≤ 1)
    (hc : mk hI.toInvertibleSheaf = mk hJ.toInvertibleSheaf * mk hK.toInvertibleSheaf)
    (L : LineBundleClass X) :
    intersectionNumber k I.subschemeι L =
      intersectionNumber k J.subschemeι L + intersectionNumber k K.subschemeι L := by
  let A := mk hJ.toInvertibleSheaf
  have splitEuler (M : LineBundleClass X) :
      eulerCharBelow k (pullback I.subschemeι M) 2 =
        eulerCharBelow k (pullback J.subschemeι M) 2 +
        eulerCharBelow k (pullback K.subschemeι (M * A)) 2 := by
    rw [← hI.eulerCharBelow_sub_eulerCharBelow_mul_mk k (di.trans_lt (by norm_num)),
      ← hJ.eulerCharBelow_sub_eulerCharBelow_mul_mk k (dj.trans_lt (by norm_num)),
      ← hK.eulerCharBelow_sub_eulerCharBelow_mul_mk k (dk.trans_lt (by norm_num)),
      hc, ← mul_assoc]
    unfold A
    abel
  have h₁ := splitEuler 1
  rw [pullback_one, pullback_one, one_mul] at h₁
  have h₂ := eulerDegree_mul_of_topologicalKrullDim_le_one k dk
    (pullback K.subschemeι L) (pullback K.subschemeι A)
  simp only [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub] at h₂ ⊢
  rw [splitEuler, pullback_mul]
  lia

end TauCeti.AlgebraicGeometry.LineBundleClass
