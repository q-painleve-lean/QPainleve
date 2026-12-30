/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Precomp
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.CanonicalSection
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect

/-! # Maps from the divisor line bundle into an interior complex -/

public noncomputable section

open CategoryTheory DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

/-- Precomposition by the canonical section of an effective Cartier divisor is
bijective in every degree for a target supported away from the divisor. -/
theorem bijective_precomp_dualSheafSection
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (h : Disjoint (I.support : Set X) (closure (cohomologySupport K))) (n : ℤ) :
    Function.Bijective (fun g : (singleFunctor X.Modules 0).obj I.sheaf.dual ⟶ K⟦n⟧ ↦
      (singleFunctor X.Modules 0).map
        ((unitHomEquivTop (X := X) I.sheaf.dual).symm I.dualSheafSection) ≫ g) := by
  refine bijective_precomp_singleFunctor_map_of_isIso_restrict _ I.support.compl ?_
    (Set.disjoint_left.mp h.symm) n
  have := hI.isInvertible_dual_sheaf
  refine isIso_restrictFunctor_map_of_isIso_app _ _ fun V hV ↦ ?_
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb := (le_nonvanishingLocus_iff I.dualSheafSection V.leTop).mp
    (by rwa [hI.nonvanishingLocus_dualSheafSection]) V (𝟙 V)
  refine (congrArg Function.Bijective ?_).mpr hb
  funext r
  exact unitHomEquivTop_symm_val_app (X := X) I.sheaf.dual I.dualSheafSection V r

/-- For a perfect target one can test disjointness on the support itself. -/
theorem bijective_precomp_dualSheafSection_of_isPerfect {I : X.IdealSheafData}
    (hI : I.IsEffectiveCartier) (hK : isPerfect X K)
    (h : Disjoint (I.support : Set X) (cohomologySupport K)) (n : ℤ) :
    Function.Bijective (fun g : (singleFunctor X.Modules 0).obj I.sheaf.dual ⟶ K⟦n⟧ ↦
      (singleFunctor X.Modules 0).map
        ((unitHomEquivTop (X := X) I.sheaf.dual).symm I.dualSheafSection) ≫ g) := by
  refine bijective_precomp_dualSheafSection hI ?_ n
  rwa [(isClosed_cohomologySupport hK).closure_eq]

end AlgebraicGeometry.Scheme.Modules
