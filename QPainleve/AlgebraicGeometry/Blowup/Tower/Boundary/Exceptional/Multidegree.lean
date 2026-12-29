/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Euler
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Boundary.Exceptional.Flag
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Dimension

/-! # The exceptional twist at a repeated geometric point

On the final surface, factor the total exceptional ideal at each selected
stage into successive residual ideals. A line of constant total intersection
d has, after twisting by the exceptional tail, degrees zero except for d−1
on the final factor. Its Euler characteristic on each total transform is d.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.BlowupTower

variable {B X : Scheme.{u}} (i : B ⟶ X) [IsClosedImmersion i] {n m : ℕ}
    (J : Fin n → {I : B.IdealSheafData // I.IsEffectiveCartier})
    (σ : Fin (m + 1) ↪o Fin n) (k : Type u) [Field k] [IsAlgClosed k]
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k]
    [SmoothOfRelativeDimension 2 (X ↘ Spec (.of k))]

/-- At repeated geometric centers the same exceptional flag simultaneously
computes the twisted degrees and Euler characteristics for every line of
constant intersection with the selected total classes. -/
theorem exists_exceptionalFlag_degree_alongBoundary
    (hJ : ∀ j, ∃ p : B, IsClosed ({p} : Set B) ∧ (J j).val = (B.fromSpecResidueField p).ker)
    (he : ∀ l, (J (σ l)).val = (J (σ 0)).val) :
    let M := alongBoundary i J
    let T := M.2.toTower
    letI : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ (X ↘ Spec (.of k))⟩
    ∃ E : Fin (m + 1) → M.1.IdealSheafData, T.IsExceptionalFlag σ E ∧
      (∀ l, (E l).comap M.2.boundaryι = (J (σ 0)).val) ∧
      (∀ l : Fin m, (residualFactors E l.castSucc).comap M.2.boundaryι = ⊤) ∧
      ∀ (L : LineBundleClass M.1) (d : ℤ),
        (∀ l, Chow.classIntersectionNumber k M.1 L (T.exceptionalClass (σ l)) = d) →
        ∀ l, let P := L * T.exceptionalTail (σ 0)
          eulerCharBelow k (pullback (E l).subschemeι P) 2 = d ∧
          intersectionNumber k (residualFactors E l).subschemeι P =
            (if l = Fin.last m then d - 1 else 0) ∧
          eulerCharBelow k (pullback (residualFactors E l).subschemeι P) 2 =
            (if l = Fin.last m then d else 1) := by
  let M := alongBoundary i J
  let T := M.2.toTower
  let f := X ↘ Spec (.of k)
  let : M.1.Over (Spec (.of k)) := ⟨T.toBase ≫ f⟩
  let : T.toBase.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : IsNoetherian X := isNoetherian_of_finiteType f
  have ht := isClosedPointTower_alongBoundary i J hJ
  have hr := ht.isRegularPointTower f
  have : M.1.IsProjectiveOver k := T.isProjectiveOver k
  obtain ⟨p, -, -⟩ := hJ (σ 0)
  have : Nonempty M.1 := ⟨M.2.boundaryι p⟩
  have : SmoothOfRelativeDimension 2 (M.1 ↘ Spec (.of k)) := ht.smoothOfRelativeDimension f
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension (M.1 ↘ Spec (.of k)) (n := 2)
  obtain ⟨E, h, hres, hdisj⟩ := exists_isExceptionalFlag_alongBoundary σ i J he
  have hTotal (j : Fin (m + 1)) : (E j).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (E j).subschemeι
  have hResidual (j : Fin (m + 1)) : (residualFactors E j).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (residualFactors E j).subschemeι
  refine ⟨E, h, hres, hdisj, ?_⟩
  intro L d hL l
  have hnum (j : Fin (m + 1)) :
      Chow.classIntersectionNumber k M.1 L (T.exceptionalClass (σ j)) -
        (hr.centreResidueDegree k (σ j) : ℤ) = d - 1 := by
    rw [hL, hr.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one]
  have hdim (j : Fin (m + 1)) : topologicalKrullDim (E j).subscheme ≤ 1 :=
    (h.cartier j).topologicalKrullDim_subscheme_le (d := 1) hd.le
  have hR :=
    (inclusion (le_residualFactors E l)).isClosedEmbedding.isInducing.topologicalKrullDim_le
  have hi := h.intersectionNumber_residual_mul_exceptionalTail k hr L (hdim 0) le_rfl hnum l
  refine ⟨?_, hi, ?_⟩
  · exact (h.eulerCharBelow_total_mul_exceptionalTail k hr L l (hdim l)
      (σ.monotone (Fin.zero_le l))).trans (hL l)
  · rw [h.eulerCharBelow_residual_eq_intersectionNumber_add k hr _ l (hR.trans (hdim l)),
      hi,
      hr.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one]
    split <;> simp

end TauCeti.AlgebraicGeometry.BlowupTower
