/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Euler
import QPainleve.AlgebraicGeometry.Blowup.Tower.ResidueDegree
import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection

/-! # Incidence of a residual component with total exceptional divisors -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag

variable {X Y : Scheme.{u}} {n m : ℕ} {T : BlowupTower X n Y}
    {σ : Fin (m + 1) ↪o Fin n} {E : Fin (m + 1) → Y.IdealSheafData}
    (h : T.IsExceptionalFlag σ E) (k : Type u) [Field k]
    [Y.Over (Spec (.of k))] [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)

local notation "D " l:arg => residualFactors E l
local notation "δ " l:arg => (IsRegularPointTower.centreResidueDegree k ht (σ l) : ℤ)

include h ht

/-- A residual component pairs negatively with its own stage and positively
with the next selected stage. All other stages, including skipped ones, contribute zero. -/
theorem intersectionNumber_residual_exceptionalClass_of_stage (i : Fin (m + 1)) (j : Fin n)
    [hP : (D i).subscheme.IsProjectiveOver k] (hd : topologicalKrullDim (D i).subscheme ≤ 1) :
    intersectionNumber k (D i).subschemeι (T.exceptionalClass j) =
      (if ∃ l : Fin (m + 1), i.val + 1 = l.val ∧ σ l = j
        then (ht.centreResidueDegree k j : ℤ) else 0) -
      (if σ i = j then (ht.centreResidueDegree k j : ℤ) else 0) := by
  have hc := isEffectiveCartier_residualFactors h.cartier h.mono
  have aux (a : Fin n) :
      (ht.centreResidueDegree k a : ℤ) * (Pi.single j 1 : Fin n → ℤ) a =
        if a = j then (ht.centreResidueDegree k j : ℤ) else 0 := by
    by_cases he : a = j <;> simp [he]
  revert hP hd
  induction i using Fin.lastCases with
  | last =>
    intro hP hd
    have H := ht.intersectionNumber_of_exceptionalClass k (hc _)
      (hd.trans_lt (by norm_num)) h.class_residual_last (0, Pi.single j 1)
    rw [picardHom_apply_single, toMul_ofMul] at H
    rw [H, ite_eq_right (by rintro ⟨l, hl, -⟩; rw [Fin.val_last] at hl; omega),
      zero_sub, neg_mul, aux]
  | cast l =>
    intro hP hd
    have H := ht.intersectionNumber_of_exceptionalClass_div k (hc _)
      (hd.trans_lt (by norm_num)) (σ.strictMono l.castSucc_lt_succ).ne
      (h.class_residual_castSucc l) (0, Pi.single j 1)
    rw [picardHom_apply_single, toMul_ofMul] at H
    have he : (∃ a : Fin (m + 1), l.castSucc.val + 1 = a.val ∧ σ a = j) ↔ σ l.succ = j := by
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact congrArg σ (Fin.ext ha)
      · exact fun h ↦ ⟨l.succ, rfl, h⟩
    rw [H, aux, aux]
    simp only [he]

/-- At selected stages the pairing is the signed incidence matrix weighted by residue degrees. -/
theorem intersectionNumber_residual_exceptionalClass (i j : Fin (m + 1))
    [(D i).subscheme.IsProjectiveOver k] (hd : topologicalKrullDim (D i).subscheme ≤ 1) :
    intersectionNumber k (D i).subschemeι (T.exceptionalClass (σ j)) =
      (if i.val + 1 = j.val then δ j else 0) - (if i = j then δ j else 0) := by
  simpa only [EmbeddingLike.apply_eq_iff_eq, exists_eq_right] using
    h.intersectionNumber_residual_exceptionalClass_of_stage k ht i (σ j) hd

/-- The selected total transform meets the previous residual component
with degree equal to the residue degree of the new centre. -/
theorem intersectionNumber_residual_succ (j : Fin m)
    [(D j.castSucc).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (D j.castSucc).subscheme ≤ 1) :
    intersectionNumber k (D j.castSucc).subschemeι
      (LineBundleClass.mk (h.cartier j.succ).toInvertibleSheaf)⁻¹ = δ j.succ := by
  rw [h.class_eq, h.intersectionNumber_residual_exceptionalClass k ht _ _ hd,
    Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl, ite_eq_right j.castSucc_lt_succ.ne, sub_zero]

/-- The selected stage is the unique total exceptional class with negative pairing
against the residual class, independently of the geometry of the residual divisor. -/
theorem classIntersectionNumber_residual_exceptionalClass_neg_iff
    (i : Fin (m + 1)) (j : Fin n) :
    Chow.classIntersectionNumber k Y
      (LineBundleClass.mk
        (isEffectiveCartier_residualFactors h.cartier h.mono i).toInvertibleSheaf)⁻¹
      (T.exceptionalClass j) < 0 ↔ σ i = j := by
  have hn := ht.centreResidueDegree_ne_zero k j
  induction i using Fin.lastCases with
  | last =>
    have H := ht.classIntersectionNumber_picardHom_exceptionalClass k
      (0, Pi.single (σ (Fin.last m)) 1) j
    rw [picardHom_apply_single, toMul_ofMul] at H
    rw [h.class_residual_last, H]
    by_cases he : σ (Fin.last m) = j
    · simp [he]; omega
    · simp [he]
  | cast l =>
    have H := ht.classIntersectionNumber_picardHom_exceptionalClass k
      ((0, Pi.single (σ l.castSucc) 1) - (0, Pi.single (σ l.succ) 1)) j
    rw [map_sub, picardHom_apply_single, picardHom_apply_single, toMul_sub, toMul_ofMul,
      toMul_ofMul, Prod.snd_sub, Pi.sub_apply] at H
    rw [h.class_residual_castSucc, H]
    by_cases he : σ l.castSucc = j
    · have hne := (σ.strictMono l.castSucc_lt_succ).ne
      rw [← he] at hn ⊢
      simp [Pi.single_eq_of_ne hne]; omega
    · by_cases hs : σ l.succ = j <;> simp [hs, he]

include k in
/-- The residual divisors are distinct even before imposing any curve hypotheses. -/
theorem injective_residualFactors : Function.Injective (residualFactors E) := by
  intro i j he
  have hc := isEffectiveCartier_residualFactors h.cartier h.mono
  apply σ.injective
  rw [← h.classIntersectionNumber_residual_exceptionalClass_neg_iff k ht,
    mk_toInvertibleSheaf_congr (hc i) (hc j) he,
    h.classIntersectionNumber_residual_exceptionalClass_neg_iff k ht]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
