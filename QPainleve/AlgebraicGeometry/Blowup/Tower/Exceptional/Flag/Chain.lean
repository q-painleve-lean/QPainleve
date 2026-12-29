/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Intersection
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Rational
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Restriction

/-! # The chain of projective lines in an exceptional flag -/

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

include h ht

variable (i : Fin (m + 1))

private theorem gluing (l : Fin m)
    (hi : ∀ a, l.castSucc ≤ a → IsIntegral (D a).subscheme)
    (e : projectiveLine k ≅ (D l.castSucc).subscheme)
    (hr : ht.centreResidueDegree k (σ l.succ) = 1) :
    IsIso (((D l.castSucc) ⊔ E l.succ).subscheme ↘ Spec (.of k)) := by
  have hd : topologicalKrullDim (D l.castSucc).subscheme = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  exact (h.isIso_sup_residual_total_iff k ht l hi hd.le).mpr hr

section

variable
    (e : ∀ l : Fin (m + 1), i ≤ l → (projectiveLine k ≅ (residualFactors E l).subscheme))
    [∀ l (hl : i ≤ l), (e l hl).hom.IsOver (Spec (.of k))]

include e

/-- Every total divisor of the flag is a rational tree. A bundle with
nonnegative component degrees has the corresponding sum on each tail. -/
theorem hasNonnegativeTreeDegree (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    (ha : ∀ l, i ≤ l → intersectionNumber k (D l).subschemeι (LineBundleClass.mk L) = d l) :
    HasNonnegativeTreeDegree k L (E i) (∑ j ∈ Finset.Ici i, d j) := by
  have hi (j : Fin m) (hj : i ≤ j.castSucc) (a) (ha : j.castSucc ≤ a) :
      IsIntegral (D a).subscheme := .of_isIso (e a (hj.trans ha)).hom
  exact hasNonnegativeTreeDegree_of_residualFactors i
    (fun j hj ↦ h.residual_union k ht j (hi j hj))
    (fun j hj ↦ h.gluing k ht j (hi j hj) (e j.castSucc hj)
      (h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _
        (e j.succ (hj.trans j.castSucc_le_succ))))
    (fun j hj ↦ .of_iso_projectiveLine (e j hj) (ha j hj))

/-- Each total transform is a rational tree even if its irreducible
components have different self-intersections. -/
theorem hasNonnegativeTreeDegree_trivial :
    HasNonnegativeTreeDegree k (InvertibleSheaf.trivial Y) (E i) 0 := by
  simpa using h.hasNonnegativeTreeDegree k ht i e (InvertibleSheaf.trivial Y)
    (fun _ ↦ 0) (by intro j _; simp [intersectionNumber_def])

end

/-- Restriction is bijective exactly when the discarded components have degree zero.
Only those components need to be projective lines of nonnegative degree. For a
nonempty interval the final gluing point must also be rational. -/
theorem bijective_tensorRestrictionMap_iff (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    {j : Fin (m + 1)} (hij : i ≤ j)
    (hi : ∀ l, i ≤ l → IsIntegral (D l).subscheme)
    (hr : i < j → ht.centreResidueDegree k (σ j) = 1)
    (e : ∀ l ∈ Finset.Ico i j, projectiveLine k ≅ (D l).subscheme)
    [∀ l (hl : l ∈ Finset.Ico i j), (e l hl).hom.IsOver (Spec (.of k))]
    (ha : ∀ l ∈ Finset.Ico i j,
      intersectionNumber k (D l).subschemeι (LineBundleClass.mk L) = d l) :
    Function.Bijective (tensorRestrictionMap k L.obj (h.mono hij)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 := by
  refine bijective_tensorRestrictionMap_of_residualFactors_iff hij
    (fun l hl _ ↦ h.residual_union k ht l (fun a ha ↦ hi a (hl.trans ha))) ?_
    (fun l hl ↦ .of_iso_projectiveLine (e l hl) (ha l hl))
  intro l hl hlt
  refine h.gluing k ht l (fun a ha ↦ hi a (hl.trans ha))
    (e _ (Finset.mem_Ico.mpr ⟨hl, hlt⟩)) ?_
  rcases (Fin.castSucc_lt_iff_succ_le.mp hlt).eq_or_lt with he | hs
  · rw [he]
    exact hr (hl.trans_lt hlt)
  exact h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _
    (e _ (Finset.mem_Ico.mpr ⟨hl.trans l.castSucc_le_succ, hs⟩))

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
