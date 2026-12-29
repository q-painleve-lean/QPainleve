/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.FinitePresentation.ProjectiveDimension
public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian
import QPainleve.Algebra.Homology.Boundaries
import TauCeti.CategoryTheory.ObjectProperty.Homology

/-! # Vector bundle boundaries of a strictly perfect complex -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect

variable {X : Scheme.{u}} {K : CochainComplex X.Modules ℤ}

/-- If the boundaries in the next degree form a vector bundle, so do the cycles. -/
theorem isFiniteLocallyFree_cycles_of_boundaries (h : isStrictlyPerfect X K) (n : ℤ)
    (hb : isFiniteLocallyFree X (kernel (K.homologyπ (n + 1)))) :
    isFiniteLocallyFree X (K.cycles n) :=
  (K.shortExact_mk_iCycles_toBoundaries (i := n) (j := n + 1) rfl).isFiniteLocallyFree_X₁
    ((isStrictlyPerfect_iff _).mp h |>.2 n) hb

variable [IsLocallyNoetherian X]

/-- Cohomology sheaves of a strictly perfect complex are coherent. -/
theorem isFinitePresentation_homology (h : isStrictlyPerfect X K) (n : ℤ) :
    (K.homology n).IsFinitePresentation := by
  have ht (i : ℤ) : isFinitePresentation X (K.X i) := by
    rw [← h.term_obj i]
    exact inferInstanceAs (h.term i).obj.IsFinitePresentation
  exact (isFinitePresentation X).prop_homology_of_prop_X_prev_X_next K n (ht _) (ht _) (ht _)

/-- Local freeness of all boundaries is intrinsic to the cohomology. The reverse
implication starts above the last nonzero term and descends through the cycles. -/
theorem isFiniteLocallyFree_boundaries_iff (h : isStrictlyPerfect X K) :
    (∀ i, isFiniteLocallyFree X (kernel (K.homologyπ i))) ↔
    ∀ (i : ℤ) (x : X), HasProjectiveDimensionLE
      (ModuleCat.of (X.presheaf.stalk x) ((K.homology i).presheaf.stalk x)) 1 := by
  constructor
  · intro hb i
    exact (TauCeti.kernelSequence_shortExact
      (K.homologyπ i)).stalk_hasProjectiveDimensionLE_of_isFiniteLocallyFree (hb i)
        (h.isFiniteLocallyFree_cycles_of_boundaries i (hb _))
  intro hd i
  obtain ⟨⟨_, b, _, hs⟩, _⟩ := (isStrictlyPerfect_iff_exists_bounds K).mp h
  have above (j : ℤ) (hj : b < j) : isFiniteLocallyFree X (kernel (K.homologyπ j)) :=
    (isFiniteLocallyFree X).prop_of_isZero
      (((hs j (Or.inr hj)).of_mono (K.iCycles j)).of_mono (kernel.ι _))
  induction i using Int.inductionOn' (b := b + 1) with
  | zero => exact above _ (by lia)
  | succ i hi _ => exact above _ (by lia)
  | pred i _ ih =>
    refine (TauCeti.kernelSequence_shortExact
      (K.homologyπ (i - 1))).isFiniteLocallyFree_X₁_of_stalk_hasProjectiveDimensionLE
        (h.isFiniteLocallyFree_cycles_of_boundaries (i - 1) ?_) (h.isFinitePresentation_homology _)
        (hd _)
    rwa [sub_add_cancel]

end AlgebraicGeometry.Scheme.Modules.isStrictlyPerfect
