/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic
import QPainleve.Algebra.BigOperators.Fin
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Pairing
import TauCeti.AlgebraicGeometry.VectorBundle.Degree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.EulerCharacteristic
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

/-! # Euler characteristics of the residual exceptional divisors

The structure sheaf of each nonfinal factor contributes the residue
degree of the earlier center. This accounts for the correction when
adding Euler characteristics across a repeated center.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {E : Fin (m + 1) → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ E) (k : Type u) [Field k]
    [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)
    [Y.IsProjectiveOver k] (hd : topologicalKrullDim Y ≤ 2)

local notation "D " l:arg => residualFactors E l
local notation "δ " l:arg => (IsRegularPointTower.centreResidueDegree k ht (σ l) : ℤ)
local notation "Pic" => Additive (LineBundleClass X) × (Fin n → ℤ)

include h hd ht

/-- The arithmetic Euler characteristic of each residual divisor. -/
theorem eulerCharBelow_residual_one (l : Fin (m + 1)) :
    eulerCharBelow k (X := (D l).subscheme) 1 2 = δ l := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  have : (D l).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (D l).subschemeι
  have hdim : topologicalKrullDim (D l).subscheme < 2 :=
    ((hD l).topologicalKrullDim_subscheme_le (d := 1) hd).trans_lt (by norm_num)
  induction l using Fin.lastCases with
  | last =>
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass k (hD _) hdim
      h.class_residual_last 0
  | cast j =>
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass_div k (hD _) hdim
      (σ.strictMono j.castSucc_lt_succ).ne (h.class_residual_castSucc j) 0

/-- The arithmetic correction to the degree of any line on a residual
factor is the residue degree of the selected center. -/
theorem eulerCharBelow_residual_eq_intersectionNumber_add (L : LineBundleClass Y)
    (l : Fin (m + 1)) :
    eulerCharBelow k (pullback (D l).subschemeι L) 2 =
      intersectionNumber k (D l).subschemeι L + δ l := by
  rw [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub,
    h.eulerCharBelow_residual_one k ht hd l, sub_add_cancel]

open FiniteLocallyFreeSheaf.FixedRank in
/-- At each step the Euler characteristic of the earlier total transform
is the sum for its two factors minus the residue degree of the later center. -/
theorem eulerCharBelow_total_castSucc (L : LineBundleClass Y) (j : Fin m) :
    eulerCharBelow k (pullback (E j.castSucc).subschemeι L) 2 =
      eulerCharBelow k (pullback (D j.castSucc).subschemeι L) 2 +
      eulerCharBelow k (pullback (E j.succ).subschemeι L) 2 - δ j.succ := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  have hp (I : Y.IdealSheafData) : I.subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k I.subschemeι
  have hdim (I : Y.IdealSheafData) (hi : I.IsEffectiveCartier) :
      topologicalKrullDim I.subscheme < 2 :=
    (hi.topologicalKrullDim_subscheme_le (d := 1) hd).trans_lt (by norm_num)
  let A := LineBundleClass.mk (h.cartier j.succ).toInvertibleSheaf
  have splitEuler (M : LineBundleClass Y) :
      eulerCharBelow k (pullback (E j.castSucc).subschemeι M) 2 =
        eulerCharBelow k (pullback (E j.succ).subschemeι M) 2 +
        eulerCharBelow k (pullback (D j.castSucc).subschemeι (M * A)) 2 := by
    have hc := h.class_residual_castSucc j
    rw [← h.class_eq, ← h.class_eq, inv_div_inv, inv_eq_iff_eq_inv, inv_div] at hc
    rw [← (h.cartier _).eulerCharBelow_sub_eulerCharBelow_mul_mk k (hdim _ (h.cartier _)),
      ← (h.cartier _).eulerCharBelow_sub_eulerCharBelow_mul_mk k (hdim _ (h.cartier _)),
      ← (hD _).eulerCharBelow_sub_eulerCharBelow_mul_mk k (hdim _ (hD _)), hc, mul_assoc,
      mul_div_cancel]
    abel
  -- The residual curve need not be integral, so use the rank-one vector bundle formula.
  have deg (a b : LineBundleClass (D j.castSucc).subscheme) :
      eulerDegree k (a * b) = eulerDegree k a + eulerDegree k b := by
    obtain ⟨P, rfl⟩ := mk_surjective a
    obtain ⟨Q, rfl⟩ := mk_surjective b
    have htens := vectorBundleDegree_twist k
      ((hD j.castSucc).topologicalKrullDim_subscheme_le (d := 1) hd)
      ((InvertibleSheaf.toFixedRankOne _).obj P) Q
    rw [Nat.cast_one, one_mul, vectorBundleDegree_toFixedRankOne_obj,
      vectorBundleDegree_eq_eulerDegree_toInvertible] at htens
    rw [← mk_tensorProduct, eulerDegree_mk, eulerDegree_mk, eulerDegree_mk]
    refine Eq.trans ?_ htens
    apply InvertibleSheaf.eulerDegree_congr
    rw [toInvertible_obj_obj,
      twist_obj_obj, InvertibleSheaf.toFixedRankOne_obj_obj,
      ObjectProperty.ιOfLE_obj_obj]
    exact P.tensorProductObjIso Q
  have hz (l : Fin (m + 1)) : eulerCharBelow k (X := (E l).subscheme) 1 2 = δ l := by
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass k (h.cartier l)
      (hdim _ (h.cartier l)) (h.class_eq l) 0
  have h₁ := splitEuler 1
  rw [pullback_one, pullback_one, one_mul, hz, hz] at h₁
  have h₂ := deg (pullback (D j.castSucc).subschemeι L) (pullback (D j.castSucc).subschemeι A)
  simp only [eulerDegree_eq_eulerCharBelow_sub, h.eulerCharBelow_residual_one k ht hd] at h₂
  rw [splitEuler, pullback_mul]
  linarith

/-- Euler characteristic of a total transform from its residual factors,
including all residue-degree corrections. -/
theorem eulerCharBelow_total_eq_sum (L : LineBundleClass Y) (l : Fin (m + 1)) :
    eulerCharBelow k (pullback (E l).subschemeι L) 2 =
      (∑ j ∈ Finset.Ici l,
        (eulerCharBelow k (pullback (D j).subschemeι L) 2 - δ j)) + δ l := by
  induction l using Fin.reverseInduction with
  | last =>
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.sum_singleton, Fin.top_eq_last,
      residualFactors_last, sub_add_cancel]
  | cast j ih =>
    rw [h.eulerCharBelow_total_castSucc k ht hd L j, ih, Fin.sum_Ici_castSucc]
    abel

/-- When intersection minus residue degree is constant, the dual exceptional
twist concentrates that degree on the final factor. This applies to every
nested choice of representatives, independently of the incidence of their
irreducible components. -/
theorem intersectionNumber_residual_mul_exceptionalTail (a : Pic) {c : ℤ}
    (ha : ∀ l, Chow.classIntersectionNumber k Y (T.picardHom a).toMul
      (T.exceptionalClass (σ l)) - δ l = c) (l : Fin (m + 1)) :
    intersectionNumber k (D l).subschemeι ((T.picardHom a).toMul * T.exceptionalTail (σ 0)) =
      if l = Fin.last m then c else 0 := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  have hp (l : Fin (m + 1)) : (D l).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (D l).subschemeι
  exact ht.intersectionNumber_mul_exceptionalTail_chain k σ (residualFactors E)
    hD (fun l ↦
      ((hD l).topologicalKrullDim_subscheme_le (d := 1) hd).trans_lt (by norm_num))
    h.class_residual_castSucc h.class_residual_last a ha l

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
