/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import QPainleve.AlgebraicGeometry.Descent.FiniteLocallyFreeSheaf.Fpqc

/-! # Testing a fixed bundle rank on an open cover -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The fixed-rank condition is local for an open cover, without assuming
quasi-coherence of the ambient sheaf. -/
theorem isVectorBundleOfRank_iff_forall_pullback (𝒰 : X.OpenCover) (M : X.Modules) (r : ℕ) :
    isVectorBundleOfRank X r M ↔
      ∀ i, isVectorBundleOfRank (𝒰.X i) r ((pullback (𝒰.f i)).obj M) := by
  refine ⟨fun h i ↦ isVectorBundleOfRank_pullback _ h, fun h ↦ ?_⟩
  have hf := (isFiniteLocallyFree_iff_forall_pullback 𝒰 M).mpr
    fun i ↦ (isVectorBundleOfRank_iff.mp (h i)).choose
  have := isQuasicoherent_of_isFiniteLocallyFree _ hf
  have hp := Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  exact (isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology 𝒰.f hp M r).mpr h

/-- On a cover by opens of a fixed scheme, restriction suffices. -/
theorem isVectorBundleOfRank_iff_of_iSup_eq_top {ι : Type*}
    (U : ι → X.Opens) (hU : iSup U = ⊤) (M : X.Modules) (r : ℕ) :
    isVectorBundleOfRank X r M ↔
      ∀ i, isVectorBundleOfRank (U i).toScheme r (M.restrict (U i).ι) := by
  rw [isVectorBundleOfRank_iff_forall_pullback (X.openCoverOfIsOpenCover U (.mk hU))]
  exact forall_congr' fun i ↦ (isVectorBundleOfRank _ _).prop_iff_of_iso
    ((restrictFunctorIsoPullback (U i).ι).app M).symm

end AlgebraicGeometry.Scheme.Modules
