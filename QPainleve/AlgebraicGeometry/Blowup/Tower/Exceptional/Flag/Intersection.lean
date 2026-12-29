/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Incidence
public import QPainleve.AlgebraicGeometry.IdealSheaf.ResidualFactors.Union
import QPainleve.AlgebraicGeometry.IntersectionNumber.Cartier
import QPainleve.AlgebraicGeometry.LineBundle.EulerDegree
import QPainleve.AlgebraicGeometry.Blowup.Tower.Projective.Curve
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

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
    [(D i).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (D i).subscheme ≤ 1) (hij : i < j) :
    intersectionNumber k (D i).subschemeι
      (LineBundleClass.mk
        (isEffectiveCartier_residualFactors h.cartier h.mono j).toInvertibleSheaf)⁻¹ =
      if i.val + 1 = j.val then δ j else 0 := by
  have H := h.intersectionNumber_residual_exceptionalClass k ht i
  induction j using Fin.lastCases with
  | last => rw [h.class_residual_last, H _ hd, ite_eq_right hij.ne, sub_zero]
  | cast l =>
    have hs := hij.trans l.castSucc_lt_succ
    have hn : i.val + 1 ≠ l.succ.val := by
      rw [Fin.val_succ]
      exact Nat.succ_ne_succ_iff.mpr (show i.val < l.val from hij).ne
    rw [h.class_residual_castSucc]
    have ha := eulerDegree_mul_of_topologicalKrullDim_le_one k hd
      (pullback (D i).subschemeι
        (T.exceptionalClass (σ l.castSucc) / T.exceptionalClass (σ l.succ)))
      (pullback (D i).subschemeι (T.exceptionalClass (σ l.succ)))
    rw [← pullback_mul, div_mul_cancel, ← intersectionNumber_def, ← intersectionNumber_def,
      ← intersectionNumber_def, H _ hd, H l.succ hd, ite_eq_right hs.ne, ite_eq_right hij.ne,
      ite_eq_right hn, sub_zero, sub_zero, add_zero] at ha
    exact ha.symm

include h k ht

/-- Distinct factors have a proper Cartier intersection. -/
theorem isEffectiveCartier_comap_residual {i j : Fin (m + 1)}
    [IsIntegral (D i).subscheme] [IsIntegral (D j).subscheme]
    (hne : i ≠ j) :
    ((D j).comap (D i).subschemeι).IsEffectiveCartier := by
  have hc := isEffectiveCartier_residualFactors h.cartier h.mono
  apply (hc j).comap_subschemeι_of_not_le
  intro hl
  exact (h.injective_residualFactors k ht).ne hne
    ((hc j).eq_of_le_of_isIntegral (hc i).locallyPrincipal hl).symm

/-- Non-neighbouring residual curves have empty intersection. -/
theorem sup_residual_eq_top_of_gap {i j : Fin (m + 1)}
    [IsIntegral (D i).subscheme] [IsIntegral (D j).subscheme]
    (hi : topologicalKrullDim (D i).subscheme ≤ 1)
    (hij : i.val + 1 < j.val) :
    D i ⊔ D j = ⊤ := by
  have he : i < j := by omega
  have hC := isEffectiveCartier_residualFactors h.cartier h.mono j
  have := T.isProjectiveOver_subscheme k (D i) hi
  have hc := h.isEffectiveCartier_comap_residual k ht he.ne
  have : RelativeDimensionLE 1 ((D i).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hi
  have := hc.isFinite_subschemeι_comp (f := (D i).subscheme ↘ Spec (.of k))
  rw [← hC.intersectionNumber_eq_zero_iff_sup_eq_top k hc,
    h.intersectionNumber_residual_of_lt k ht hi he, ite_eq_right hij.ne]

/-- Consecutive factors meet at a single reduced rational point when
the new centre is rational over the base field. -/
theorem isIso_sup_residual_succ_iff (j : Fin m)
    [IsIntegral (D j.castSucc).subscheme] [IsIntegral (D j.succ).subscheme]
    (hi : topologicalKrullDim (D j.castSucc).subscheme ≤ 1) :
    IsIso (((D j.castSucc) ⊔ (D j.succ)).subscheme ↘ Spec (.of k)) ↔
      ht.centreResidueDegree k (σ j.succ) = 1 := by
  have hs := j.castSucc_lt_succ
  have hC := isEffectiveCartier_residualFactors h.cartier h.mono j.succ
  have := T.isProjectiveOver_subscheme k (D j.castSucc) hi
  have hc := h.isEffectiveCartier_comap_residual k ht hs.ne
  have : RelativeDimensionLE 1 ((D j.castSucc).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr hi
  have := hc.isFinite_subschemeι_comp (f := (D j.castSucc).subscheme ↘ Spec (.of k))
  rw [← hC.intersectionNumber_eq_one_iff_isIso_sup k hc,
    h.intersectionNumber_residual_of_lt k ht hi hs,
    Fin.val_castSucc, Fin.val_succ, ite_eq_left rfl, Nat.cast_eq_one]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
