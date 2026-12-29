/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

import QPainleve.AlgebraicGeometry.Blowup.Tower.Intersection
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
    [X.Over (Spec (.of k))] [X.IsProjectiveOver k] [IsIntegral X]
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
  have : IsIntegral M.1 := ht.isIntegral f
  have : SmoothOfRelativeDimension 2 (M.1 ↘ Spec (.of k)) := ht.smoothOfRelativeDimension f
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension (M.1 ↘ Spec (.of k)) (n := 2)
  obtain ⟨E, h, hres, hdisj⟩ := exists_isExceptionalFlag_alongBoundary σ i J he
  refine ⟨E, h, hres, hdisj, ?_⟩
  intro L d hL l
  obtain ⟨a, ha⟩ := (ht.bijective_picardHom f).surjective (Additive.ofMul L)
  have heq : (T.picardHom a).toMul = L := congrArg Additive.toMul ha
  have hnum (j : Fin (m + 1)) :
      Chow.classIntersectionNumber k M.1 (T.picardHom a).toMul (T.exceptionalClass (σ j)) -
        (hr.centreResidueDegree k (σ j) : ℤ) = d - 1 := by
    rw [heq, hL, hr.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one]
  have hi := h.intersectionNumber_residual_mul_exceptionalTail k hr hd.le a hnum l
  rw [heq] at hi
  refine ⟨?_, hi, ?_⟩
  · have : (E l).subscheme.IsProjectiveOver k :=
      Scheme.IsProjectiveOver.of_isClosedImmersion k (E l).subschemeι
    have hdim : topologicalKrullDim (E l).subscheme < 2 :=
      ((h.cartier l).topologicalKrullDim_subscheme_le (d := 1) hd.le).trans_lt (by norm_num)
    by_cases hl : l = 0
    · subst l
      have heuler := hr.eulerCharBelow_pullback_mul_exceptionalTail_eq_classIntersectionNumber
        k (h.cartier 0) hdim (h.class_eq 0) a
      rw [heq] at heuler
      exact heuler.trans (hL 0)
    have heuler := hr.eulerCharBelow_pullback_mul_exceptionalTail k (h.cartier l) hdim
      (σ.strictMono (lt_of_le_of_ne (Fin.zero_le l) (Ne.symm hl))).le (h.class_eq l) a
    rw [← hr.classIntersectionNumber_picardHom_exceptionalClass k a, heq] at heuler
    exact heuler.trans (hL l)
  · rw [h.eulerCharBelow_residual_eq_intersectionNumber_add k hr hd.le, hi,
      hr.centreResidueDegree_eq_one_of_isAlgClosed k, Nat.cast_one]
    split <;> simp

end TauCeti.AlgebraicGeometry.BlowupTower
