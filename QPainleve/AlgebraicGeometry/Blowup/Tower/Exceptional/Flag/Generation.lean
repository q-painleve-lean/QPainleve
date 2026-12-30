/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Chain
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Class
import QPainleve.Algebra.BigOperators.Fin
import TauCeti.AlgebraicGeometry.LineBundle.Semiample.Basic

/-! # Global generation on an exceptional chain from total intersection numbers -/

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

variable (i : Fin (m + 1))
    (hi : ∀ j, i ≤ j → IsIntegral (residualFactors E j).subscheme)
    (hr : ∀ j, i ≤ j → ht.centreResidueDegree k (σ j) = 1)
    (hd : ∀ j, i ≤ j → topologicalKrullDim (residualFactors E j).subscheme ≤ 1)
    {l : Fin n} (hl : l ≤ σ i) (L : LineBundleClass Y)

local notation "q" => fun j : Fin (m + 1) ↦
  Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j))
local notation "p" => fun j : Fin (m + 1) ↦ (q) j - 1
local notation "r" => fun j : Fin (m + 1) ↦ Fin.lastCases (motive := fun _ ↦ ℤ) ((p) (Fin.last m))
  (fun a ↦ (p) a.castSucc - (p) a.succ) j

include h ht hr hd hl

private theorem intersectionNumber_residual_eq (j) (hj : i ≤ j) :
    intersectionNumber k (residualFactors E j).subschemeι (L * T.exceptionalTail l) = (r) j := by
  rw [h.intersectionNumber_residual_mul_exceptionalTail k ht L j
    (hl.trans (σ.monotone hj)) (hd j hj)]
  induction j using Fin.lastCases with
  | last => simp [hr _ hj]
  | cast a => simp [hr _ hj, hr _ (hj.trans a.castSucc_le_succ)]

include hi

/-- Weakly decreasing positive total intersections suffice for the tree calculation.
The residual degrees are the successive drops, followed by the last intersection
minus one. Their sum recovers the first intersection minus one. -/
theorem hasNonnegativeTreeDegree_mul_exceptionalTail
    (hm : AntitoneOn (q) (Set.Ici i)) (hp : 0 < (q) (Fin.last m))
    (N : InvertibleSheaf Y) (hN : LineBundleClass.mk N = L * T.exceptionalTail l) :
    HasNonnegativeTreeDegree k N (E i) ((p) i).toNat := by
  choose e he using fun j (hj : i ≤ j) ↦ by
    have := hi j hj
    exact (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k ht j (hd j hj)).mpr
      (hr j hj)
  have hn (j) (hj : i ≤ j) : 0 ≤ (r) j := by
    induction j using Fin.lastCases with
    | last => simpa only [Fin.lastCases_last, sub_nonneg, zero_add] using Int.add_one_le_of_lt hp
    | cast a =>
      simp only [Fin.lastCases_castSucc, sub_nonneg, sub_le_sub_iff_right]
      exact hm hj (hj.trans a.castSucc_le_succ) a.castSucc_le_succ
  have hs : (∑ j ∈ Finset.Ici i, ((r) j).toNat) = ((p) i).toNat := by
    have heq : ∑ j ∈ Finset.Ici i, (r) j = (p) i :=
      Fin.sum_Ici_eq_of_add_eq (g := (p)) (fun j ↦ by simp) (by simp) i
    rw [← heq, ← Int.toNat_natCast (∑ j ∈ Finset.Ici i, ((r) j).toNat), Nat.cast_sum]
    exact congrArg Int.toNat (Finset.sum_congr rfl fun j hj ↦
      Int.toNat_of_nonneg (hn j (Finset.mem_Ici.mp hj)))
  rw [← hs]
  apply h.hasNonnegativeTreeDegree k ht i e
  intro j hj
  rw [hN, h.intersectionNumber_residual_eq k ht i hr hd hl L j hj, Int.toNat_of_nonneg (hn j hj)]

/-- After twisting by the exceptional tail, global generation on the total divisor
is equivalent to weak decrease of the original total intersections and positivity
of the last one. -/
theorem isGloballyGenerated_pullback_mul_exceptionalTail_iff :
    (pullback (E i).subschemeι (L * T.exceptionalTail l)).IsGloballyGenerated ↔
      AntitoneOn (q) (Set.Ici i) ∧ 0 < (q) (Fin.last m) := by
  refine ⟨fun hg ↦ ?_, fun ⟨hm, hp⟩ ↦ ?_⟩
  · have hn (j) (hj : i ≤ j) : 0 ≤ (r) j := by
      have := hi j hj
      obtain ⟨e, he⟩ :=
        (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k ht j (hd j hj)).mpr
          (hr j hj)
      have hg' := hg.pullback (inclusion ((h.mono hj).trans (le_residualFactors E j)))
      rw [pullback_comp, inclusion_subschemeι] at hg'
      rw [← h.intersectionNumber_residual_eq k ht i hr hd hl L j hj,
        ← intersectionNumber_comp_of_isIso e.hom
        (comp_over e.hom (Spec (.of k))), intersectionNumber_def, ← pullback_comp]
      exact (isNef_iff_eulerDegree_nonneg
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)).mp ((hg'.pullback e.hom).isNef k _)
    constructor
    · apply antitoneOn_of_succ_le Set.ordConnected_Ici
      intro a hmax ha _
      induction a using Fin.lastCases with
      | last => exact absurd (by simp [← Fin.top_eq_last] : IsMax (Fin.last m)) hmax
      | cast j =>
        simpa only [Fin.lastCases_castSucc, sub_nonneg, sub_le_sub_iff_right,
          Fin.orderSucc_castSucc] using hn _ ha
    · have hlast := hn _ (Fin.le_last i)
      simpa only [Fin.lastCases_last, sub_nonneg, Int.lt_iff_add_one_le, zero_add] using hlast
  · obtain ⟨N, hN⟩ := LineBundleClass.mk_surjective (L * T.exceptionalTail l)
    rw [← hN, pullback_mk, isGloballyGenerated_mk_iff]
    exact (h.hasNonnegativeTreeDegree_mul_exceptionalTail k ht i hi hr hd hl L hm hp N
      hN).isGloballyGenerated

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
