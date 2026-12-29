/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Euler
import QPainleve.AlgebraicGeometry.Blowup.Tower.ResidueDegree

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

/-- The diagonal degree is negative, but the same total class has nonnegative
degree on any other residual. Only the tested residual needs to be projective. -/
theorem residualFactors_ne {i j : Fin (m + 1)}
    [(D i).subscheme.IsProjectiveOver k] (hd : topologicalKrullDim (D i).subscheme ≤ 1)
    (hne : i ≠ j) : D i ≠ D j := by
  intro he
  have H := h.intersectionNumber_residual_exceptionalClass k ht i i hd
  have : (D j).subscheme.IsProjectiveOver k := by rw [← he]; infer_instance
  rw [he, h.intersectionNumber_residual_exceptionalClass k ht _ _ (he ▸ hd),
    ite_eq_right hne.symm, ite_eq_right (show i.val + 1 ≠ i.val by lia), ite_eq_left rfl] at H
  have := ht.centreResidueDegree_ne_zero k (σ i)
  split at H <;> omega

/-- The residual divisors are distinguished by their degrees against
the total classes, even before a description of their components. -/
theorem injective_residualFactors
    (hp : ∀ i, (D i).subscheme.IsProjectiveOver k)
    (hd : ∀ i, topologicalKrullDim (D i).subscheme ≤ 1) :
    Function.Injective (residualFactors E) := by
  intro i j he
  exact Classical.byContradiction fun hne ↦ h.residualFactors_ne k ht (hd i) hne he

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
