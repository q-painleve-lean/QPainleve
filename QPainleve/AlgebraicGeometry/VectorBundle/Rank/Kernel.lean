/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.ShortExact
public import QPainleve.AlgebraicGeometry.VectorBundle.Zero
import TauCeti.Algebra.Homology.ShortComplex.ShortExact
import TauCeti.CategoryTheory.Abelian.Images

/-! # Kernel rank when the cokernel has fixed rank -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M N : Y.Modules}

/-- Over a nonempty scheme the rank of a vector bundle is unique. -/
theorem eq_of_isVectorBundleOfRank [Nonempty Y] {r s : ℕ}
    (hr : isVectorBundleOfRank Y r M) (hs : isVectorBundleOfRank Y s M) : r = s := by
  obtain ⟨x⟩ := ‹Nonempty Y›
  exact ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
    (isVectorBundleOfRank_iff.mp hr).choose_spec x).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp
        (isVectorBundleOfRank_iff.mp hs).choose_spec x)

/-- A morphism between bundles with bundle cokernel has bundle kernel.
The integer relation records both rank bounds on nonempty schemes. -/
theorem exists_isVectorBundleOfRank_kernel_of_cokernel [Nonempty Y]
    (a : M ⟶ N) {r s k : ℕ}
    (hr : isVectorBundleOfRank Y r M) (hs : isVectorBundleOfRank Y s N)
    (hk : isVectorBundleOfRank Y k (cokernel a)) :
    ∃ n : ℕ, isVectorBundleOfRank Y n (kernel a) ∧ (n : ℤ) - k = (r : ℤ) - s := by
  have h₁ := TauCeti.kernelSequence_shortExact (cokernel.π a)
  have h₂ := TauCeti.kernelSequence_shortExact (Abelian.factorThruImage a)
  have hi : isVectorBundleOfRank Y (s - k) (Abelian.image a) :=
    isVectorBundleOfRank_X₁_of_shortExact h₁ hs hk
  have hn := isVectorBundleOfRank_X₁_of_shortExact h₂ hr hi
  refine ⟨_, (isVectorBundleOfRank Y _).prop_of_iso
    (TauCeti.Abelian.kernelFactorThruImage a) hn, ?_⟩
  have ea := eq_of_isVectorBundleOfRank hs (isVectorBundleOfRank_X₂_of_shortExact h₁ hi hk)
  have eb := eq_of_isVectorBundleOfRank hr (isVectorBundleOfRank_X₂_of_shortExact h₂ hn hi)
  omega

end AlgebraicGeometry.Scheme.Modules
