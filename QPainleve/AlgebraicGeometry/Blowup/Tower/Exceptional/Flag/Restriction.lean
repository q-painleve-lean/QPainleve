/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Chain
import QPainleve.AlgebraicGeometry.IdealSheaf.ProjectiveCurve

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
    (hi : ∀ i, IsIntegral (D i).subscheme)
    (hr : ∀ i, ht.centreResidueDegree k (σ i) = 1)
    (hd : ∀ i, topologicalKrullDim (D i).subscheme ≤ 1)
    {l : Fin n} (hl : l ≤ σ 0)
    (L : LineBundleClass Y) {d : ℕ}
    (ha : ∀ i, Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ i)) = (d : ℤ) + 1)
    (N : InvertibleSheaf Y) (hN : LineBundleClass.mk N = L * T.exceptionalTail l)
    (i : Fin (m + 1)) :
    HasNonnegativeTreeDegree k N (E i) d ∧
      ∀ j, ∀ hij : i ≤ j, Function.Bijective (tensorRestrictionMap k N.obj (h.mono hij)) := by
  choose e he using fun i ↦
    (h.exists_iso_projectiveLine_iff_centreResidueDegree_eq_one k ht i (hd i)).mpr (hr i)
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  have := T.toBase.isProper_over (Spec (.of k))
  have H (j) : Chow.classIntersectionNumber k Y L (T.exceptionalClass (σ j)) - δ j = d := by
    rw [ha, hr j, Nat.cast_one, add_sub_cancel_right]
  let r (j : Fin (m + 1)) := if j = Fin.last m then d else 0
  have hdeg (j) : intersectionNumber k (D j).subschemeι (LineBundleClass.mk N) = r j := by
    have := isProjectiveOver_subscheme_of_topologicalKrullDim_le_one k (D j) (hd j)
    rw [hN, h.intersectionNumber_residual_mul_exceptionalTail k ht L hl H j (hd j)]
    simp [r]
  constructor
  · simpa [r, Fin.le_last] using h.hasNonnegativeTreeDegree k ht e N r hdeg i
  intro j hij
  refine (h.bijective_tensorRestrictionMap_iff k ht e N r hdeg hij).mpr fun l hl ↦ ?_
  exact ite_eq_right (((Finset.mem_Ico.mp hl).2.trans_le (Fin.le_last _)).ne)

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
