/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Basic
import QPainleve.Algebra.BigOperators.Fin
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Pairing
import QPainleve.AlgebraicGeometry.LineBundle.EulerDegree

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
    [Y.Over (Spec (.of k))]

local notation "D " l:arg => residualFactors E l

private theorem projective_of_le {I J : Y.IdealSheafData} [I.subscheme.IsProjectiveOver k]
    (hIJ : I ≤ J) : J.subscheme.IsProjectiveOver k := by
  have : (inclusion hIJ).IsOver (Spec (.of k)) := by
    constructor
    change inclusion hIJ ≫ I.subschemeι ≫ (Y ↘ Spec (.of k)) = J.subschemeι ≫ _
    rw [inclusion_subschemeι_assoc]
  exact Scheme.IsProjectiveOver.of_isClosedImmersion k (inclusion hIJ)

include h in
private theorem projective_succ (j : Fin m) [(E j.castSucc).subscheme.IsProjectiveOver k] :
    (E j.succ).subscheme.IsProjectiveOver k :=
  projective_of_le k (h.mono j.castSucc_lt_succ.le)

private theorem projective_residual (l : Fin (m + 1)) [(E l).subscheme.IsProjectiveOver k] :
    (D l).subscheme.IsProjectiveOver k :=
  projective_of_le k (le_residualFactors E l)

private theorem dim_of_le {I J : Y.IdealSheafData} (hIJ : I ≤ J)
    (hd : topologicalKrullDim I.subscheme ≤ 1) : topologicalKrullDim J.subscheme ≤ 1 :=
  (inclusion hIJ).isClosedEmbedding.isInducing.topologicalKrullDim_le.trans hd

variable [X.Over (Spec (.of k))]
    [T.toBase.IsOver (Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    (ht : IsRegularPointTower X T)

local notation "δ " l:arg => (IsRegularPointTower.centreResidueDegree k ht (σ l) : ℤ)

include h ht

/-- The arithmetic Euler characteristic of each residual divisor. -/
theorem eulerCharBelow_residual_one (l : Fin (m + 1)) [hP : (D l).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (D l).subscheme ≤ 1) :
    eulerCharBelow k (X := (D l).subscheme) 1 2 = δ l := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  have hdim : topologicalKrullDim (D l).subscheme < 2 :=
    hd.trans_lt (by norm_num)
  revert hP
  induction l using Fin.lastCases with
  | last =>
    intro hP
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass k (hD (Fin.last m)) hdim
      h.class_residual_last 0
  | cast j =>
    intro hP
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass_div k (hD j.castSucc) hdim
      (σ.strictMono j.castSucc_lt_succ).ne (h.class_residual_castSucc j) 0

/-- The arithmetic correction to the degree of any line on a residual
factor is the residue degree of the selected center. -/
theorem eulerCharBelow_residual_eq_intersectionNumber_add (L : LineBundleClass Y)
    (l : Fin (m + 1)) [(D l).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (D l).subscheme ≤ 1) :
    eulerCharBelow k (pullback (D l).subschemeι L) 2 =
      intersectionNumber k (D l).subschemeι L + δ l := by
  rw [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub,
    h.eulerCharBelow_residual_one k ht l hd, sub_add_cancel]

/-- At each step the Euler characteristic of the earlier total transform
is the sum for its two factors minus the residue degree of the later center. -/
theorem eulerCharBelow_total_castSucc (L : LineBundleClass Y) (j : Fin m)
    [(E j.castSucc).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (E j.castSucc).subscheme ≤ 1) :
    eulerCharBelow k (pullback (E j.castSucc).subschemeι L) 2 =
      eulerCharBelow k (pullback (D j.castSucc).subschemeι L) 2 +
      eulerCharBelow k (pullback (E j.succ).subschemeι L) 2 - δ j.succ := by
  have hD := isEffectiveCartier_residualFactors h.cartier h.mono
  have hE := h.projective_succ k j
  have hR := projective_residual (E := E) k j.castSucc
  have hs := dim_of_le (h.mono j.castSucc_lt_succ.le) hd
  have hr := dim_of_le (le_residualFactors E j.castSucc) hd
  have hc := h.class_residual_castSucc j
  rw [← h.class_eq, ← h.class_eq, inv_div_inv, inv_eq_iff_eq_inv, inv_div] at hc
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have : IsProper (Y ↘ Spec (.of k)) := by
    rw [← comp_over T.toBase (Spec (.of k))]
    infer_instance
  have ha := intersectionNumber_eq_add_of_mk_eq_mul k (h.cartier j.castSucc)
    (h.cartier j.succ) (hD j.castSucc) hd hs hr (by rw [hc, mul_div_cancel]) L
  have hz (l : Fin (m + 1)) [(E l).subscheme.IsProjectiveOver k]
      (hl : topologicalKrullDim (E l).subscheme ≤ 1) :
      eulerCharBelow k (X := (E l).subscheme) 1 2 = δ l := by
    simpa using ht.eulerCharBelow_pullback_of_exceptionalClass k (h.cartier l)
      (hl.trans_lt (by norm_num)) (h.class_eq l) 0
  simp only [intersectionNumber_def, eulerDegree_eq_eulerCharBelow_sub,
    hz _ hd, hz _ hs, h.eulerCharBelow_residual_one k ht j.castSucc hr] at ha
  lia

/-- Euler characteristic of a total transform from its residual factors,
including all residue-degree corrections. -/
theorem eulerCharBelow_total_eq_sum (L : LineBundleClass Y) (l : Fin (m + 1))
    [hP : (E l).subscheme.IsProjectiveOver k] (hd : topologicalKrullDim (E l).subscheme ≤ 1) :
    eulerCharBelow k (pullback (E l).subschemeι L) 2 =
      (∑ j ∈ Finset.Ici l,
        (eulerCharBelow k (pullback (D j).subschemeι L) 2 - δ j)) + δ l := by
  revert hP hd
  induction l using Fin.reverseInduction with
  | last =>
    intro _ _
    rw [← Fin.top_eq_last, Finset.Ici_top, Finset.sum_singleton, Fin.top_eq_last,
      residualFactors_last, sub_add_cancel]
  | cast j ih =>
    intro hP hd
    have := h.projective_succ k j
    rw [h.eulerCharBelow_total_castSucc k ht L j hd,
      ih (dim_of_le (h.mono j.castSucc_lt_succ.le) hd), Fin.sum_Ici_castSucc]
    abel

/-- On a selected total transform, the tail twist converts Euler
characteristic into the untwisted intersection with its class. -/
theorem eulerCharBelow_total_mul_exceptionalTail (L : LineBundleClass Y)
    {i : Fin n} (j : Fin (m + 1)) [(E j).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (E j).subscheme ≤ 1) (hi : i ≤ σ j) :
    eulerCharBelow k (pullback (E j).subschemeι (L * T.exceptionalTail i)) 2 =
      Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j)) := by
  exact ht.eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber k
    (h.cartier j) hd hi (h.class_eq j) L

/-- On a nonfinal factor the twisted degree is the difference of the
two successive total intersections corrected by their residue degrees. -/
theorem intersectionNumber_residual_castSucc_mul_exceptionalTail (L : LineBundleClass Y)
    {i : Fin n} (j : Fin m) [(E j.castSucc).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (E j.castSucc).subscheme ≤ 1) (hi : i ≤ σ j.castSucc) :
    intersectionNumber k (D j.castSucc).subschemeι (L * T.exceptionalTail i) =
      (Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j.castSucc)) - δ j.castSucc) -
      (Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j.succ)) - δ j.succ) := by
  have hE := h.projective_succ k j
  have hR := projective_residual (E := E) k j.castSucc
  have hs := h.eulerCharBelow_total_castSucc k ht (L * T.exceptionalTail i) j hd
  rw [h.eulerCharBelow_total_mul_exceptionalTail k ht L _ hd hi,
    h.eulerCharBelow_total_mul_exceptionalTail k ht L _
      (dim_of_le (h.mono j.castSucc_lt_succ.le) hd)
      (hi.trans (σ.monotone j.castSucc_lt_succ.le)),
    h.eulerCharBelow_residual_eq_intersectionNumber_add k ht _ _
      (dim_of_le (le_residualFactors E j.castSucc) hd)] at hs
  lia

/-- On the final factor the twisted degree is the last total intersection
minus its residue degree. -/
theorem intersectionNumber_residual_last_mul_exceptionalTail (L : LineBundleClass Y)
    {i : Fin n} [(E (Fin.last m)).subscheme.IsProjectiveOver k]
    (hd : topologicalKrullDim (E (Fin.last m)).subscheme ≤ 1) (hi : i ≤ σ (Fin.last m)) :
    intersectionNumber k (D (Fin.last m)).subschemeι (L * T.exceptionalTail i) =
      Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ (Fin.last m))) -
        δ (Fin.last m) := by
  have hR := projective_residual (E := E) k (Fin.last m)
  rw [eq_sub_iff_add_eq, ← h.eulerCharBelow_residual_eq_intersectionNumber_add k ht _ _
    (dim_of_le (le_residualFactors E (Fin.last m)) hd), residualFactors_last,
    h.eulerCharBelow_total_mul_exceptionalTail k ht L _ hd hi]

/-- When intersection minus residue degree is constant, the dual exceptional
twist concentrates that degree on the final factor. This applies to every
nested choice of representatives, independently of the incidence of their
irreducible components. -/
theorem intersectionNumber_residual_mul_exceptionalTail (L : LineBundleClass Y)
    [(E 0).subscheme.IsProjectiveOver k] (hd : topologicalKrullDim (E 0).subscheme ≤ 1)
    {i : Fin n} (hi : i ≤ σ 0) {c : ℤ}
    (ha : ∀ l, Chow.classIntersectionNumber k Y L
      (T.exceptionalClass (σ l)) - δ l = c) (l : Fin (m + 1)) :
    intersectionNumber k (D l).subschemeι (L * T.exceptionalTail i) =
      if l = Fin.last m then c else 0 := by
  have hE (j : Fin (m + 1)) : (E j).subscheme.IsProjectiveOver k :=
    projective_of_le k (h.mono (Fin.zero_le j))
  induction l using Fin.lastCases with
  | last =>
    rw [h.intersectionNumber_residual_last_mul_exceptionalTail k ht L
      (dim_of_le (h.mono (Fin.zero_le _)) hd)
      (hi.trans (σ.monotone (Fin.zero_le _))), ha, ite_eq_left rfl]
  | cast j =>
    rw [h.intersectionNumber_residual_castSucc_mul_exceptionalTail k ht L j
      (dim_of_le (h.mono (Fin.zero_le _)) hd)
      (hi.trans (σ.monotone (Fin.zero_le _))), ha, ha, sub_self, ite_eq_right j.castSucc_ne_last]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
