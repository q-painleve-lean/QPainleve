/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Chain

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
local notation "δ " l:arg => (IsRegularPointTower.centreResidueDegree k ht (σ l) : ℤ)

include h ht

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
  choose e he using fun j (hj : i ≤ j) ↦ by
    have := hi j hj
    exact (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k ht j (hd j hj)).mpr
      (hr j hj)
  have H (j) (hj : i ≤ j) :
      Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j)) - δ j = d := by
    rw [ha j hj, hr j hj, Nat.cast_one, add_sub_cancel_right]
  let r (j : Fin (m + 1)) := if j = Fin.last m then d else 0
  have hdeg (j) (hj : i ≤ j) :
      intersectionNumber k (D j).subschemeι (LineBundleClass.mk N) = r j := by
    rw [hN, h.intersectionNumber_residual_mul_exceptionalTail k ht L j
      (hl.trans (σ.monotone hj)) (hd j hj)]
    induction j using Fin.lastCases with
    | last => simp [r, H _ hj]
    | cast a =>
      simp [r, H _ hj, H _ (hj.trans a.castSucc_le_succ), a.castSucc_ne_last]
  constructor
  · simpa [r, Fin.le_last] using h.hasNonnegativeTreeDegree k ht i e N r hdeg
  intro j hij
  refine (h.bijective_tensorRestrictionMap_iff k ht i N r hij
    (fun a ha _ ↦ h.not_le_residual k ht a (fun b hb ↦ hi b (ha.trans hb))) (fun _ ↦ hr j hij)
    (fun a ha ↦ e a (Finset.mem_Ico.mp ha).1)
    (fun a ha ↦ hdeg a (Finset.mem_Ico.mp ha).1)).mpr fun l hl ↦ ?_
  exact ite_eq_right (((Finset.mem_Ico.mp hl).2.trans_le (Fin.le_last _)).ne)

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
