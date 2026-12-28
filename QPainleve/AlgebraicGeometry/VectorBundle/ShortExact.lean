/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.ShortExact
import TauCeti.Algebra.Homology.ShortComplex.ShortExact

/-! # Rank additivity for short exact sequences of vector bundles -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}}

/-- Adding the rank of the new quotient computes the new step rank. -/
theorem isVectorBundleOfRank_add_of_mono {A B : Y.Modules} (j : A ⟶ B) [Mono j] {r s : ℕ}
    (hr : isVectorBundleOfRank Y r A) (hs : isVectorBundleOfRank Y s (cokernel j)) :
    isVectorBundleOfRank Y (r + s) B := by
  obtain ⟨ha, ha'⟩ := isVectorBundleOfRank_iff.mp hr
  obtain ⟨hc, hc'⟩ := isVectorBundleOfRank_iff.mp hs
  exact (FiniteLocallyFreeSheaf.FixedRank.ofShortExact
    (E := ⟨⟨A, ha⟩, ha'⟩) (G := ⟨⟨_, hc⟩, hc'⟩) (M := B)
    (f := j) (g := cokernel.π j) (hz := cokernel.condition j)
    (TauCeti.cokernelSequence_shortExact j)).isVectorBundleOfRank_obj_obj

end AlgebraicGeometry.Scheme.Modules
