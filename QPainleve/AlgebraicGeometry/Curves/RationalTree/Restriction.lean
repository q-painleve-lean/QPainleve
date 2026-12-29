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
    {k : Type u} [Field k] [X.Over (Spec (.of k))]
    {L : InvertibleSheaf X}

/-- Sections extend across an interval of a chain if the bundle is generated on each
discarded component and each gluing point is rational. No positivity is needed on the tail. -/
theorem surjective_tensorRestrictionMap_of_residualFactors
    {i j : Fin (m + 1)} (hij : i ≤ j) (he : E i ≤ E j)
    (hu : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      E l.castSucc = residualFactors E l.castSucc ⊓ E l.succ)
    (hp : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      IsIso ((residualFactors E l.castSucc ⊔ E l.succ).subscheme ↘ Spec (.of k)))
    (hg : ∀ l : Fin m, i ≤ l.castSucc → l.castSucc < j →
      ((InvertibleSheaf.pullback (residualFactors E l.castSucc).subschemeι).obj
        L).IsGloballyGenerated) :
    Function.Surjective (tensorRestrictionMap k L.obj he) := by
  suffices ∃ h : E i ≤ E j, Function.Surjective (tensorRestrictionMap k L.obj h) from
    this.choose_spec
  clear he
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := le_antisymm hij (Fin.zero_le _)
    subst i
    exact ⟨le_rfl, by rw [tensorRestrictionMap_refl]; exact Function.surjective_id⟩
  | succ l ih =>
    rcases hij.eq_or_lt with rfl | hl
    · exact ⟨le_rfl, by rw [tensorRestrictionMap_refl]; exact Function.surjective_id⟩
    have hle : i ≤ l.castSucc := Nat.le_of_lt_succ hl
    have hs := l.castSucc_lt_succ
    obtain ⟨hx, hsurj⟩ := ih hle (fun a ha hb ↦ hu a ha (hb.trans hs))
      (fun a ha hb ↦ hp a ha (hb.trans hs)) (fun a ha hb ↦ hg a ha (hb.trans hs))
    have hu' := hu l hle hs
    have hy : E l.castSucc ≤ E l.succ := hu'.le.trans inf_le_right
    have H : Function.Surjective (tensorRestrictionMap k L.obj hy) := by
      have := hp l hle hs
      have : PreservesLimits (tensorLeft L.obj) :=
        SheafOfModules.preservesLimits_tensorLeft_of_isLocallyFree L.obj
      suffices ∀ (I : X.IdealSheafData), I = residualFactors E l.castSucc ⊓ E l.succ →
          ∀ h : I ≤ E l.succ, Function.Surjective (tensorRestrictionMap k L.obj h) from
        this _ hu' _
      rintro _ rfl h
      exact surjective_tensorRestrictionMap_inf_le_right
        (surjective_tensorRestrictionMap_of_isGloballyGenerated le_sup_left (hg l hle hs))
    refine ⟨hx.trans hy, ?_⟩
    simpa only [Function.comp_def, tensorRestrictionMap_comp_apply] using H.comp hsurj

variable
    (hu : ∀ i : Fin m, E i.castSucc = residualFactors E i.castSucc ⊓ E i.succ)
    (hp : ∀ i : Fin m,
      IsIso ((residualFactors E i.castSucc ⊔ E i.succ).subscheme ↘ Spec (.of k)))
    {d : Fin (m + 1) → ℕ}
    (ha : ∀ i, HasNonnegativeTreeDegree k L (residualFactors E i) (d i))

include hu in
/-- Each glued suffix contains the next one as a closed subscheme. -/
theorem monotone_of_eq_residualFactors_inf_succ : Monotone E :=
  Fin.monotone_iff_le_succ.mpr fun i ↦ (hu i).le.trans inf_le_right

local notation "res " h:arg =>
  tensorRestrictionMap k L.obj (monotone_of_eq_residualFactors_inf_succ hu h)

include hu hp ha

private theorem surjective_of_treeDegree {i j : Fin (m + 1)} (hij : i ≤ j) :
    Function.Surjective (res hij) :=
  surjective_tensorRestrictionMap_of_residualFactors hij
    (monotone_of_eq_residualFactors_inf_succ hu hij) (fun l _ _ ↦ hu l) (fun l _ _ ↦ hp l)
    (fun l _ _ ↦ (ha l.castSucc).isGloballyGenerated)

/-- The kernel records exactly the degrees on the discarded components. -/
theorem finrank_ker_tensorRestrictionMap_of_residualFactors
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Module.finrank k (LinearMap.ker (res hij)) =
      ∑ l ∈ Finset.Ico i j, d l := by
  have H := hasNonnegativeTreeDegree_of_residualFactors hu hp ha
  have := Module.finite_of_finrank_eq_succ (H i).finrank_cohomology_zero
  have hs := surjective_of_treeDegree hu hp ha hij
  rw [LinearMap.finrank_ker_eq_sub_of_surjective _ hs, (H i).finrank_cohomology_zero,
    (H j).finrank_cohomology_zero, Nat.add_sub_add_right]
  have h : Finset.Ici i \ Finset.Ici j = Finset.Ico i j := by
    ext x
    simp
  rw [← h, ← Finset.sum_sdiff (Finset.Ici_subset_Ici.mpr hij), Nat.add_sub_cancel]

/-- Sections extend uniquely exactly when all discarded degrees vanish. -/
theorem bijective_tensorRestrictionMap_of_residualFactors_iff
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    Function.Bijective (res hij) ↔
      ∀ l ∈ Finset.Ico i j, d l = 0 := by
  have H := hasNonnegativeTreeDegree_of_residualFactors hu hp ha i
  have := Module.finite_of_finrank_eq_succ H.finrank_cohomology_zero
  have hs := surjective_of_treeDegree hu hp ha hij
  rw [Function.Bijective, and_iff_left hs, ← LinearMap.ker_eq_bot,
    ← Submodule.finrank_eq_zero,
    finrank_ker_tensorRestrictionMap_of_residualFactors hu hp ha hij,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)]

end AlgebraicGeometry.Scheme.IdealSheafData
