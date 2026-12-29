/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Intersection
public import QPainleve.AlgebraicGeometry.Blowup.Tower.Exceptional.Flag.Rational
public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Restriction
import QPainleve.AlgebraicGeometry.IntersectionNumber.Cartier
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.Finite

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

variable (e : ∀ i, projectiveLine k ≅ (residualFactors E i).subscheme)
    [∀ i, (e i).hom.IsOver (Spec (.of k))]

include h ht e

/-- At every step the total divisor is the union of the current
component and the remaining tail, glued at one reduced rational point. -/
theorem residual_union_and_isIso_sup (j : Fin m) :
    E j.castSucc = D j.castSucc ⊓ E j.succ ∧
      IsIso (((D j.castSucc) ⊔ E j.succ).subscheme ↘ Spec (.of k)) := by
  have hp (i) : (D i).subscheme.IsProjectiveOver k :=
    Scheme.IsProjectiveOver.of_isClosedImmersion k (e i).inv
  have hi (i) : IsIntegral (D i).subscheme := .of_isIso (e i).hom
  have hd (i) : topologicalKrullDim (D i).subscheme = 1 :=
    (e i).hom.homeomorph.isHomeomorph.topologicalKrullDim_eq.symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one k)
  have he := h.injective_residualFactors k ht
  refine ⟨eq_residualFactors_inf_succ h.cartier h.mono hi he j, ?_⟩
  have hc := (h.cartier j.succ).comap_subschemeι_of_not_le
    (not_le_residualFactors_castSucc h.cartier h.mono hi he j)
  have : RelativeDimensionLE 1 ((D j.castSucc).subscheme ↘ Spec (.of k)) :=
    (relativeDimensionLE_iff_of_field _).mpr (hd _).le
  have := hc.isFinite_subschemeι_comp (f := (D j.castSucc).subscheme ↘ Spec (.of k))
  rw [← (h.cartier j.succ).intersectionNumber_eq_one_iff_isIso_sup k hc,
    h.intersectionNumber_residual_succ k ht _ (hd _).le,
    h.centreResidueDegree_eq_one_of_iso_projectiveLine k ht _ (e j.succ), Nat.cast_one]

/-- Every total divisor of the flag is a rational tree. A bundle with
nonnegative component degrees has the corresponding sum on each tail. -/
theorem hasNonnegativeTreeDegree (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    (ha : ∀ i, intersectionNumber k (D i).subschemeι (LineBundleClass.mk L) = d i)
    (i : Fin (m + 1)) :
    HasNonnegativeTreeDegree k L (E i) (∑ j ∈ Finset.Ici i, d j) :=
  hasNonnegativeTreeDegree_of_residualFactors
    (fun j ↦ (h.residual_union_and_isIso_sup k ht e j).1)
    (fun j ↦ (h.residual_union_and_isIso_sup k ht e j).2)
    (fun j ↦ .of_iso_projectiveLine (e j) (ha j)) i

/-- For nonnegative multidegree, restriction to a later total transform
is bijective exactly when the omitted components all have degree zero. -/
theorem bijective_tensorRestrictionMap_iff (L : InvertibleSheaf Y) (d : Fin (m + 1) → ℕ)
    (ha : ∀ i, intersectionNumber k (D i).subschemeι (LineBundleClass.mk L) = d i)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Function.Bijective (tensorRestrictionMap k L.obj (h.mono hij)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 :=
  bijective_tensorRestrictionMap_of_residualFactors_iff
    (fun j ↦ (h.residual_union_and_isIso_sup k ht e j).1)
    (fun j ↦ (h.residual_union_and_isIso_sup k ht e j).2)
    (fun j ↦ .of_iso_projectiveLine (e j) (ha j)) hij

/-- Each total transform is a rational tree even if its irreducible
components have different self-intersections. -/
theorem hasNonnegativeTreeDegree_trivial (i : Fin (m + 1)) :
    HasNonnegativeTreeDegree k (InvertibleSheaf.trivial Y) (E i) 0 := by
  simpa using h.hasNonnegativeTreeDegree k ht e (InvertibleSheaf.trivial Y)
    (fun _ ↦ 0) (by intro j; simp [intersectionNumber_def]) i

end TauCeti.AlgebraicGeometry.BlowupTower.IsExceptionalFlag
