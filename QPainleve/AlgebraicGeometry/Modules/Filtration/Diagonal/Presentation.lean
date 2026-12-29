/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Local
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Presentation
import QPainleve.AlgebraicGeometry.VectorBundle.Zero

/-! # Finite presentation of the obstruction at every diagonal cut -/

public noncomputable section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}

namespace Filtration

variable [Fintype I] {P : I → ℤ → Subobject M} {d : I → ℕ} {e : ℤ}
    (ha : ∀ i, Antitone (P i))
    (hg : ∀ i n, isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n))))))

include ha hg

/-- The obstruction at any cut is finitely presented. One bound is enough,
and the cut need not be comparable with the initial witness. -/
theorem HasDiagonalIndex.isFinitePresentation_cokernel (h : HasDiagonalIndex P d e)
    (c : I → ℤ) :
    (cokernel (quotientDiagonal (fun i ↦ P i (c i)))).IsFinitePresentation := by
  obtain ⟨n, hn⟩ := h.exists_uniform_interval ha hg
  obtain ⟨r, s, hr, hs, -⟩ := hn c _ (inf_le_left (b := fun _ ↦ -(n : ℤ))) inf_le_right
  have := hr.epi
  have hf := (isVectorBundleOfRank_iff.mp hr.rank).choose.2
  exact isFinitePresentation_cokernel_quotientDiagonal_of_le
    (V := fun i ↦ P i ((c ⊓ fun _ ↦ -(n : ℤ)) i)) (fun i ↦ ha i inf_le_left)
    (by infer_instance) (isVectorBundleOfRank_iff.mp hs).choose.2

/-- Finite presentation is local even if no single lower bound works over the base. -/
theorem HasLocalDiagonalIndex.isFinitePresentation_cokernel (h : HasLocalDiagonalIndex P d e)
    (c : I → ℤ) :
    (cokernel (quotientDiagonal (fun i ↦ P i (c i)))).IsFinitePresentation := by
  refine isFinitePresentation_of_isFinitePresentation_restrict _
    (fun U : Y.affineOpens ↦ U.val) (iSup_affineOpens_eq_top Y) fun U ↦ ?_
  cases isEmpty_or_nonempty U.val.toScheme with
  | inl he =>
    exact (isVectorBundleOfRank_iff.mp (isVectorBundleOfRank_of_isEmpty (r := 0))).choose.2
  | inr hne =>
    have : IsAffine U.val.toScheme := U.property
    have H := (hasLocalDiagonalIndex_iff.mp h U.val.ι).isFinitePresentation_cokernel
      (fun i ↦ (pulled_mono U.val.ι).comp_antitone (ha i))
      (fun i n ↦ isVectorBundleOfRank_pulledCokernel U.val.ι
        (ha i (Int.le_add_one (le_refl n))) (by infer_instance) (hg i n)) c
    exact (SheafOfModules.isFinitePresentation U.val.toScheme.ringCatSheaf).prop_of_iso
      (((restrictFunctorIsoPullback U.val.ι).app _ ≪≫
        pulledDiagonalCokernelIso (fun i ↦ P i (c i)) U.val.ι).symm) H

end Filtration
end AlgebraicGeometry.Scheme.Modules
