/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Curves.RationalTree.Residual
import QPainleve.AlgebraicGeometry.IdealSheaf.Tensor.MayerVietoris
import TauCeti.LinearAlgebra.Dimension.Submodule

/-! # Restriction to tails of a chain with nonnegative degrees -/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry LineBundleClass
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

open CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}} {m : ℕ} {E : Fin (m + 1) → X.IdealSheafData}
    {k : Type u} [Field k] [X.Over (Spec (.of k))] (hm : Monotone E)
    (hu : ∀ i : Fin m, E i.castSucc = residualFactors E i.castSucc ⊓ E i.succ)
    (hp : ∀ i : Fin m,
      IsIso ((residualFactors E i.castSucc ⊔ E i.succ).subscheme ↘ Spec (.of k)))
    {L : InvertibleSheaf X} {d : Fin (m + 1) → ℕ}
    (ha : ∀ i, HasNonnegativeTreeDegree k L (residualFactors E i) (d i))

include hu hp ha

/-- Sections extend to an earlier tail by extending across one node at a time. -/
theorem surjective_tensorRestrictionMap_of_residualFactors
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Function.Surjective (tensorRestrictionMap k L.obj (hm hij)) := by
  have H (l : Fin m) :
      Function.Surjective (tensorRestrictionMap k L.obj (hm l.castSucc_le_succ)) := by
    have hc := ha l.castSucc
    have : PreservesLimits (tensorLeft L.obj) :=
      SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
    suffices ∀ (I : X.IdealSheafData), I = residualFactors E l.castSucc ⊓ E l.succ →
        ∀ hx : I ≤ E l.succ, Function.Surjective (tensorRestrictionMap k L.obj hx) from
      this _ (hu l) _
    rintro _ rfl hx
    exact surjective_tensorRestrictionMap_inf_le_right
      (surjective_tensorRestrictionMap_of_isGloballyGenerated le_sup_left hc.isGloballyGenerated)
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm hij (Fin.zero_le _)
    subst i
    rw [tensorRestrictionMap_refl]
    exact Function.surjective_id
  | succ l ih =>
    rcases hij.eq_or_lt with rfl | hl
    · rw [tensorRestrictionMap_refl]
      exact Function.surjective_id
    · have hle : i ≤ l.castSucc := Nat.le_of_lt_succ hl
      simpa only [Function.comp_def, tensorRestrictionMap_comp_apply] using
        (H l).comp (ih hle)

/-- The kernel records exactly the degrees on the discarded components. -/
theorem finrank_ker_tensorRestrictionMap_of_residualFactors
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Module.finrank k (LinearMap.ker (tensorRestrictionMap k L.obj (hm hij))) =
      ∑ l ∈ Finset.Ico i j, d l := by
  have H := hasNonnegativeTreeDegree_of_residualFactors hu hp ha
  have := Module.finite_of_finrank_eq_succ (H i).finrank_cohomology_zero
  have hs := surjective_tensorRestrictionMap_of_residualFactors hm hu hp ha hij
  rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, (H i).finrank_cohomology_zero,
    (H j).finrank_cohomology_zero, Nat.add_sub_add_right]
  have h : Finset.Ici i \ Finset.Ici j = Finset.Ico i j := by
    ext x
    simp
  rw [← h, ← Finset.sum_sdiff (Finset.Ici_subset_Ici.mpr hij), Nat.add_sub_cancel]

/-- Sections extend uniquely exactly when all discarded degrees vanish. -/
theorem bijective_tensorRestrictionMap_of_residualFactors_iff
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Function.Bijective (tensorRestrictionMap k L.obj (hm hij)) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 := by
  have H := hasNonnegativeTreeDegree_of_residualFactors hu hp ha i
  have := Module.finite_of_finrank_eq_succ H.finrank_cohomology_zero
  have hs := surjective_tensorRestrictionMap_of_residualFactors hm hu hp ha hij
  rw [Function.Bijective, and_iff_left hs, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero,
    finrank_ker_tensorRestrictionMap_of_residualFactors hm hu hp ha hij,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]

end AlgebraicGeometry.Scheme.IdealSheafData
