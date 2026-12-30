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
    (hn : ¬ E l.succ ≤ residualFactors E l.castSucc)
    (e : projectiveLine k ≅ (D l.castSucc).subscheme)
    (hr : ht.centreResidueDegree k (σ l.succ) = 1) :
    E l.castSucc = D l.castSucc ⊓ E l.succ ∧
      IsIso (((D l.castSucc) ⊔ E l.succ).subscheme ↘ Spec (.of k)) := by
  have hd : topologicalKrullDim (D l.castSucc).subscheme = 1 :=
    e.hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  have : IsIntegral (D l.castSucc).subscheme := .of_isIso e.hom
  exact ⟨eq_residualFactors_inf_succ l (h.cartier _).locallyPrincipal
    (h.mono l.castSucc_le_succ) hn, (h.isIso_sup_residual_total_iff k ht l hn hd.le).mpr hr⟩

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
  have glue (j : Fin m) (hj : i ≤ j.castSucc) :=
    h.gluing k ht j (h.not_le_residual k ht j
      (fun a ha ↦ .of_isIso (e a (hj.trans ha)).hom)) (e j.castSucc hj)
      (h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _
        (e j.succ (hj.trans j.castSucc_le_succ)))
  exact hasNonnegativeTreeDegree_of_residualFactors i
    (fun j hj ↦ (glue j hj).1) (fun j hj ↦ (glue j hj).2)
    (fun j hj ↦ .of_iso_projectiveLine (e j hj) (ha j hj))

end

variable (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    {j : Fin (m + 1)} (hij : i ≤ j)
    (hn : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j → ¬ E l.succ ≤ residualFactors E l.castSucc)
    (hr : i < j → ht.centreResidueDegree k (σ j) = 1)
    (e : ∀ l ∈ Finset.Ico i j, projectiveLine k ≅ (residualFactors E l).subscheme)
    [∀ l (hl : l ∈ Finset.Ico i j), (e l hl).hom.IsOver (Spec (.of k))]
    (ha : ∀ l ∈ Finset.Ico i j,
      intersectionNumber k (residualFactors E l).subschemeι (LineBundleClass.mk L) = d l)

include hn hr e

private theorem gluing_Ico (a : Fin m) (ha : i ≤ a.castSucc) (hb : a.castSucc < j) :
    E a.castSucc = D a.castSucc ⊓ E a.succ ∧
      IsIso (((D a.castSucc) ⊔ E a.succ).subscheme ↘ Spec (.of k)) := by
  apply h.gluing k ht a (hn a ha hb) (e _ (Finset.mem_Ico.mpr ⟨ha, hb⟩))
  rcases (Fin.castSucc_lt_iff_succ_le.mp hb).eq_or_lt with he | hs
  · rw [he]
    exact hr (ha.trans_lt hb)
  exact h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _
    (e _ (Finset.mem_Ico.mpr ⟨ha.trans a.castSucc_le_succ, hs⟩))

include ha

/-- On an interval of rational components with nonnegative degree, restriction to the
remaining tail is onto. Its kernel is finite of dimension the sum of the discarded
degrees, without any cohomology assumption on the remaining tail. -/
theorem surjective_and_finrank_ker_tensorRestrictionMap :
    Function.Surjective (tensorRestrictionMap k L.obj (h.mono hij)) ∧
      Module.Finite k (LinearMap.ker (tensorRestrictionMap k L.obj (h.mono hij))) ∧
      Module.finrank k (LinearMap.ker (tensorRestrictionMap k L.obj (h.mono hij))) =
        ∑ l ∈ Finset.Ico i j, d l := by
  have glue := h.gluing_Ico k ht i hn hr e
  have ht' (l) (hl : l ∈ Finset.Ico i j) :
      HasNonnegativeTreeDegree k L (D l) (d l) :=
    .of_iso_projectiveLine (e l hl) (ha l hl)
  exact ⟨surjective_tensorRestrictionMap_of_isGloballyGenerated_residualFactors hij
    (fun l hl hlt ↦ (glue l hl hlt).1) (fun l hl hlt ↦ (glue l hl hlt).2)
    (fun l hl hlt ↦ (ht' _ (Finset.mem_Ico.mpr ⟨hl, hlt⟩)).isGloballyGenerated),
    finite_and_finrank_ker_tensorRestrictionMap_of_residualFactors hij
      (fun l hl hlt ↦ (glue l hl hlt).1) (fun l hl hlt ↦ (glue l hl hlt).2) ht'⟩

/-- Restriction is bijective exactly when the discarded components have degree zero.
Only the discarded components must be projective lines of nonnegative degree
and meet their tails properly. The retained tail may be reducible. For a
nonempty interval the final gluing point must also be rational. -/
theorem bijective_tensorRestrictionMap_iff :
    Function.Bijective (tensorRestrictionMap k L.obj (h.mono hij)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 := by
  have glue := h.gluing_Ico k ht i hn hr e
  exact bijective_tensorRestrictionMap_of_residualFactors_iff hij
    (fun l hl hlt ↦ (glue l hl hlt).1) (fun l hl hlt ↦ (glue l hl hlt).2)
    (fun l hl ↦ .of_iso_projectiveLine (e l hl) (ha l hl))

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
