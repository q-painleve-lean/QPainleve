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

/-- A residual and its remaining tail meet at a reduced rational point
when the next centre has degree one. -/
theorem residual_union_and_isIso_sup (j : Fin m)
    (hi : ∀ a, j.castSucc ≤ a → IsIntegral (D a).subscheme)
    (hd : topologicalKrullDim (D j.castSucc).subscheme ≤ 1)
    (hr : ht.centreResidueDegree k (σ j.succ) = 1) :
    E j.castSucc = D j.castSucc ⊓ E j.succ ∧
      IsIso (((D j.castSucc) ⊔ E j.succ).subscheme ↘ Spec (.of k)) :=
  ⟨h.residual_union k ht j hi, (h.isIso_sup_residual_total_iff k ht j hi hd).mpr hr⟩

variable (i : Fin (m + 1))
    (e : ∀ l : Fin (m + 1), i ≤ l → (projectiveLine k ≅ (residualFactors E l).subscheme))
    [∀ l (hl : i ≤ l), (e l hl).hom.IsOver (Spec (.of k))]

include e

private theorem gluing (j : Fin m) (hj : i ≤ j.castSucc) :
    E j.castSucc = D j.castSucc ⊓ E j.succ ∧
      IsIso (((D j.castSucc) ⊔ E j.succ).subscheme ↘ Spec (.of k)) := by
  have hd : topologicalKrullDim (D j.castSucc).subscheme = 1 :=
    (e j.castSucc hj).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  exact h.residual_union_and_isIso_sup k ht j
    (fun a ha ↦ .of_isIso (e a (hj.trans ha)).hom) hd.le
    (h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _
      (e j.succ (hj.trans j.castSucc_le_succ)))

/-- Every total divisor of the flag is a rational tree. A bundle with
nonnegative component degrees has the corresponding sum on each tail. -/
theorem hasNonnegativeTreeDegree (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    (ha : ∀ l, i ≤ l → intersectionNumber k (D l).subschemeι (LineBundleClass.mk L) = d l) :
    HasNonnegativeTreeDegree k L (E i) (∑ j ∈ Finset.Ici i, d j) :=
  hasNonnegativeTreeDegree_of_residualFactors i
    (fun j hj ↦ (h.gluing k ht i e j hj).1)
    (fun j hj ↦ (h.gluing k ht i e j hj).2)
    (fun j hj ↦ .of_iso_projectiveLine (e j hj) (ha j hj))

/-- For nonnegative multidegree, restriction to a later total transform
is bijective exactly when the omitted components all have degree zero. -/
theorem bijective_tensorRestrictionMap_iff (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    {j : Fin (m + 1)} (hij : i ≤ j)
    (ha : ∀ l ∈ Finset.Ico i j,
      intersectionNumber k (D l).subschemeι (LineBundleClass.mk L) = d l) :
    Function.Bijective (tensorRestrictionMap k L.obj (h.mono hij)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 :=
  bijective_tensorRestrictionMap_of_residualFactors_iff hij
    (fun l hl _ ↦ (h.gluing k ht i e l hl).1)
    (fun l hl _ ↦ (h.gluing k ht i e l hl).2)
    (fun l hl ↦ .of_iso_projectiveLine (e l (Finset.mem_Ico.mp hl).1) (ha l hl))

/-- Each total transform is a rational tree even if its irreducible
components have different self-intersections. -/
theorem hasNonnegativeTreeDegree_trivial :
    HasNonnegativeTreeDegree k (InvertibleSheaf.trivial Y) (E i) 0 := by
  simpa using h.hasNonnegativeTreeDegree k ht i e (InvertibleSheaf.trivial Y)
    (fun _ ↦ 0) (by intro j _; simp [intersectionNumber_def])

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
