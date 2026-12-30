/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Generation
import TauCeti.Order.Fin.Induction

/-! # Restriction of sections after the exceptional tail twist -/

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

private theorem sum_drops_Ico {i j : Fin (m + 1)} (hij : i ≤ j)
    (f : Fin (m + 1) → ℤ) (hm : AntitoneOn f (Set.Icc i j)) :
    ∑ a ∈ Finset.Ico i j, (f a - f (Order.succ a)).toNat = (f i - f j).toNat := by
  induction i, j, hij using Fin.le_induction_castSucc with
  | refl => simp
  | succ i a hia ih =>
    have hlt := a.castSucc_lt_succ
    have he := (Finset.insert_Ico_right_eq_Ico_succ_of_not_isMax hia hlt.not_isMax).symm
    rw [Fin.orderSucc_castSucc] at he
    rw [he, Finset.sum_insert (by simp), Fin.orderSucc_castSucc,
      ih (hm.mono (Set.Icc_subset_Icc_right hlt.le))]
    have h₁ := hm ⟨le_rfl, hia.trans hlt.le⟩ ⟨hia, hlt.le⟩ hia
    have h₂ := hm ⟨hia, hlt.le⟩ ⟨hia.trans hlt.le, le_rfl⟩ hlt.le
    lia

include h ht

local notation "q " L:arg => fun j : Fin (m + 1) ↦
  Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j))

/-- The restriction kernel measures the drop of the untwisted total intersections.
Only the discarded components have to be integral curves. The intersection at
the retained end need not be positive. -/
theorem surjective_and_finrank_ker_tensorRestrictionMap_mul_exceptionalTail
    {i j : Fin (m + 1)} (hij : i ≤ j)
    (hn : ∀ a : Fin m, i ≤ a.castSucc → a.castSucc < j → ¬ E a.succ ≤ D a.castSucc)
    (hi : ∀ a ∈ Finset.Ico i j, IsIntegral (D a).subscheme)
    (hd : ∀ a ∈ Finset.Ico i j, topologicalKrullDim (D a).subscheme ≤ 1)
    (hr : i < j → ∀ a ∈ Finset.Icc i j, ht.centreResidueDegree k (σ a) = 1)
    {l : Fin n} (hl : l ≤ σ i) (L : LineBundleClass Y)
    (hm : AntitoneOn (q L) (Set.Icc i j))
    (N : InvertibleSheaf Y) (hN : LineBundleClass.mk N = L * T.exceptionalTail l) :
    Function.Surjective (tensorRestrictionMap k N.obj (h.mono hij)) ∧
      Module.Finite k (LinearMap.ker (tensorRestrictionMap k N.obj (h.mono hij))) ∧
      Module.finrank k (LinearMap.ker (tensorRestrictionMap k N.obj (h.mono hij))) =
        ((q L) i - (q L) j).toNat := by
  choose e he using fun a (ha : a ∈ Finset.Ico i j) ↦ by
    have := hi a ha
    exact (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k ht a (hd a ha)).mpr
      (hr ((Finset.mem_Ico.mp ha).1.trans_lt (Finset.mem_Ico.mp ha).2) a
        (Finset.Ico_subset_Icc_self ha))
  let d := fun a ↦ ((q L) a - (q L) (Order.succ a)).toNat
  have hd' (a) (ha : a ∈ Finset.Ico i j) :
      intersectionNumber k (D a).subschemeι (LineBundleClass.mk N) = d a := by
    obtain ⟨hl', ht'⟩ := Finset.mem_Ico.mp ha
    rw [hN, h.intersectionNumber_residual_mul_exceptionalTail k ht L a
      (hl.trans (σ.monotone hl')) (hd a ha)]
    induction a using Fin.lastCases with
    | last => exact absurd ht' (Fin.le_last _).not_gt
    | cast a =>
      have hr := hr (hl'.trans_lt ht')
      have hs := Fin.castSucc_lt_iff_succ_le.mp ht'
      have hs' := hl'.trans a.castSucc_le_succ
      have hm' := hm ⟨hl', ht'.le⟩ ⟨hs', hs⟩ a.castSucc_le_succ
      simp only [Fin.lastCases_castSucc, hr _ (Finset.mem_Icc.mpr ⟨hl', ht'.le⟩),
        hr _ (Finset.mem_Icc.mpr ⟨hs', hs⟩), d, Fin.orderSucc_castSucc,
        Int.toNat_of_nonneg (sub_nonneg.mpr hm'), sub_sub_sub_cancel_right]
  have hs : ∑ a ∈ Finset.Ico i j, d a = ((q L) i - (q L) j).toNat :=
    sum_drops_Ico hij (q L) hm
  rw [← hs]
  exact h.surjective_and_finrank_ker_tensorRestrictionMap k ht i N d hij hn
    (fun h ↦ hr h _ (Finset.mem_Icc.mpr ⟨hij, le_rfl⟩)) e hd'

/-- On an integral-component flag with rational centres, constant
positive intersections with the total classes force the twisted
degree to concentrate on the last component. Every total divisor
passes the rational-tree test, and restriction to any later one
is a bijection on global sections. -/
theorem treeDegree_and_bijective_restriction_mul_exceptionalTail
    (i : Fin (m + 1))
    (hi : ∀ j, i ≤ j → IsIntegral (D j).subscheme)
    (hr : ∀ j, i ≤ j → ht.centreResidueDegree k (σ j) = 1)
    (hd : ∀ j, i ≤ j → topologicalKrullDim (D j).subscheme ≤ 1)
    {l : Fin n} (hl : l ≤ σ i)
    (L : LineBundleClass Y) {d : ℕ}
    (ha : ∀ j, i ≤ j → Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j)) = (d : ℤ) + 1)
    (N : InvertibleSheaf Y) (hN : LineBundleClass.mk N = L * T.exceptionalTail l) :
    HasNonnegativeTreeDegree k N (E i) d ∧
      ∀ j, ∀ hij : i ≤ j, Function.Bijective (tensorRestrictionMap k N.obj (h.mono hij)) := by
  constructor
  · have hm : AntitoneOn (q L) (Set.Ici i) := by
      intro a hia b hb _
      exact le_of_eq ((ha a hia).trans (ha b hb).symm).symm
    have hp : 0 < (q L) (Fin.last m) := by
      simp only [ha _ (Fin.le_last _)]
      lia
    simpa [ha i le_rfl] using
      h.hasNonnegativeTreeDegree_mul_exceptionalTail k ht i hi hr hd hl L hm hp N hN
  intro j hij
  obtain ⟨hs, hf, hk⟩ := h.surjective_and_finrank_ker_tensorRestrictionMap_mul_exceptionalTail
    k ht hij (fun a ha _ ↦ h.not_le_residual k ht a (fun b hb ↦ hi b (ha.trans hb)))
    (fun a ha ↦ hi a (Finset.mem_Ico.mp ha).1) (fun a ha ↦ hd a (Finset.mem_Ico.mp ha).1)
    (fun _ a ha ↦ hr a (Finset.mem_Icc.mp ha).1) hl L
    (fun a hia b hb _ ↦ le_of_eq ((ha b hb.1).trans (ha a hia.1).symm)) N hN
  rw [Function.Bijective, and_iff_left hs, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero, hk]
  simp only [ha i le_rfl, ha j hij, sub_self, Int.toNat_zero]

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
