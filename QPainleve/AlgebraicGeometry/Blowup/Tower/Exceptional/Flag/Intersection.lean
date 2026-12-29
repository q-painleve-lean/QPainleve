/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Incidence
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors.Union
import QPainleve.AlgebraicGeometry.IntersectionNumber.Cartier
import QPainleve.AlgebraicGeometry.IdealSheaf.Dimension
import QPainleve.AlgebraicGeometry.Blowup.Tower.Projective.Curve

/-! # Intersections of the residual exceptional curves -/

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

include h ht in
/-- Only the next component contributes to the intersection of a
residual curve with a later residual divisor. -/
theorem intersectionNumber_residual_of_lt {i j : Fin (m + 1)}
    [IsIntegral (D i).subscheme]
    (hd : topologicalKrullDim (D i).subscheme ≤ 1) (hij : i < j) :
    intersectionNumber k (D i).subschemeι
      (LineBundleClass.mk
        (isEffectiveCartier_residualFactors h.cartier h.mono j).toInvertibleSheaf)⁻¹ =
      if i.val + 1 = j.val then δ j else 0 := by
  have := T.isProjectiveOver_subscheme k (D i) hd
  have H := h.intersectionNumber_residual_exceptionalClass k ht i
  have : RelativeDimensionLE 1 ((D i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hd
  induction j using Fin.lastCases with
  | last => rw [h.class_residual_last, H _ hd, ite_eq_right hij.ne, sub_zero]
  | cast l =>
    have hs := hij.trans l.castSucc_lt_succ
    have hn : i.val + 1 ≠ l.succ.val := by
      rw [Fin.val_succ]
      exact Nat.succ_ne_succ_iff.mpr (show i.val < l.val from hij).ne
    rw [h.class_residual_castSucc, div_eq_mul_inv, intersectionNumber_mul_of_isIntegral,
      intersectionNumber_inv_of_isIntegral, H _ hd, H _ hd, ite_eq_right hs.ne, ite_eq_right hij.ne,
      ite_eq_right hn, sub_zero, sub_zero, neg_zero, add_zero]

variable (hi : ∀ i, IsIntegral (residualFactors E i).subscheme)
    (hd : ∀ i, topologicalKrullDim (residualFactors E i).subscheme = 1)

include h k ht hi hd

/-- Distinct factors have a proper Cartier intersection. -/
theorem isEffectiveCartier_comap_residual {i j : Fin (m + 1)} (hne : i ≠ j) :
    ((D j).comap (D i).subschemeι).IsEffectiveCartier := by
  apply (isEffectiveCartier_residualFactors h.cartier h.mono j).comap_subschemeι_of_not_le
  intro hl
  have hp (l) := T.isProjectiveOver_subscheme k (D l) (hd l).le
  exact hne.symm (h.injective_residualFactors k ht hp (fun l ↦ (hd l).le)
    (eq_of_le_of_integral_curves (hd j).le (hd i) hl))

/-- Non-neighbouring residual curves have empty intersection. -/
theorem sup_residual_eq_top_of_gap {i j : Fin (m + 1)} (hij : i.val + 1 < j.val) :
    D i ⊔ D j = ⊤ := by
  have he : i < j := by omega
  have hC := isEffectiveCartier_residualFactors h.cartier h.mono j
  have := T.isProjectiveOver_subscheme k (D i) (hd _).le
  rw [← hC.intersectionNumber_eq_zero_iff_sup_eq_top k
    (h.isEffectiveCartier_comap_residual k ht hi hd he.ne) (hd i).le,
    h.intersectionNumber_residual_of_lt k ht (hd i).le he, ite_eq_right hij.ne]

/-- Consecutive factors meet at a single reduced rational point when
the new centre is rational over the base field. -/
theorem isIso_sup_residual_succ_iff (j : Fin m) :
    IsIso (((D j.castSucc) ⊔ (D j.succ)).subscheme ↘ Spec (.of k)) ↔
      ht.centreResidueDegree k (σ j.succ) = 1 := by
  have hs := j.castSucc_lt_succ
  have hC := isEffectiveCartier_residualFactors h.cartier h.mono j.succ
  have := T.isProjectiveOver_subscheme k (D j.castSucc) (hd _).le
  rw [← hC.intersectionNumber_eq_one_iff_isIso_sup k
    (h.isEffectiveCartier_comap_residual k ht hi hd hs.ne) (hd _).le,
    h.intersectionNumber_residual_of_lt k ht (hd _).le hs,
    Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl, Nat.cast_eq_one]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
