/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.LineBundle.Dual

/-! # Rank of a tensor product of vector bundles -/

public noncomputable section

open CategoryTheory MonoidalCategory TauCeti TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {L M : Y.Modules}

/-- Tensoring vector bundles multiplies their prescribed ranks. -/
theorem isVectorBundleOfRank_tensor {r s : ℕ} (hL : isVectorBundleOfRank Y r L)
    (hM : isVectorBundleOfRank Y s M) : isVectorBundleOfRank Y (r * s) (L ⊗ M) := by
  obtain ⟨hl, hr⟩ := isVectorBundleOfRank_iff.mp hL
  obtain ⟨hm, hs⟩ := isVectorBundleOfRank_iff.mp hM
  let A : FiniteLocallyFreeSheaf.FixedRank Y r := ⟨⟨L, hl⟩, hr⟩
  let B : FiniteLocallyFreeSheaf.FixedRank Y s := ⟨⟨M, hm⟩, hs⟩
  simpa only [FiniteLocallyFreeSheaf.FixedRank.tensor_obj_obj] using
    (A.tensor B).isVectorBundleOfRank_obj_obj

variable (K : InvertibleSheaf Y)

/-- Tensoring with a line bundle preserves finite local freeness, even when
the rank of the module varies across the base. -/
theorem isFiniteLocallyFree_tensor_line (hM : isFiniteLocallyFree Y M) :
    isFiniteLocallyFree Y (M ⊗ K.obj) :=
  (isFiniteLocallyFree Y).prop_tensor hM (Y.isInvertible_le_isFiniteLocallyFree _ K.property)

/-- Twisting preserves and reflects every prescribed vector bundle rank. -/
theorem isVectorBundleOfRank_tensor_line_iff {r : ℕ} :
    isVectorBundleOfRank Y r (M ⊗ K.obj) ↔ isVectorBundleOfRank Y r M := by
  have ht (U : InvertibleSheaf Y) {N : Y.Modules} (h : isVectorBundleOfRank Y r N) :
      isVectorBundleOfRank Y r (N ⊗ U.obj) := by
    have hk : isVectorBundleOfRank Y 1 U.obj := by
      rw [isVectorBundleOfRank_one]
      exact U.property
    simpa only [mul_one] using isVectorBundleOfRank_tensor h hk
  refine ⟨fun h ↦ ?_, ht K⟩
  exact (isVectorBundleOfRank Y r).prop_of_iso
    (K.tensorRightDualEquivalence.counitIso.app M) (by
      rw [Functor.comp_obj, InvertibleSheaf.tensorRightDualEquivalence_inverse,
        InvertibleSheaf.tensorRightDualEquivalence_functor]
      exact ht K.dual h)

end AlgebraicGeometry.Scheme.Modules
