/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Product
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Interval
public import QPainleve.AlgebraicGeometry.Modules.Subobject.IntervalRestriction
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal

/-! # Propagation of the kernel rank of an epic diagonal

Enlarging the subobjects preserves epimorphy. The quotient of the two kernels
is a product of the interval quotients, so their ranks add. For a descending
filtration this computes the change under an arbitrary lowering of the bounds.
-/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y T : Scheme.{u}} {M : Y.Modules} {I : Type*}
    {U V : I → Subobject M} {r : ℕ}

/-- The simultaneous quotient map is epic and its kernel is a bundle of rank `r`. -/
structure HasDiagonalRank [Finite I] (U : I → Subobject M) (r : ℕ) : Prop where
  epi : Epi (quotientDiagonal U)
  rank : isVectorBundleOfRank Y r (⨅ i, U i : Subobject M)

variable [Fintype I] {d : I → ℕ}

/-- The difference between the two intersections has the sum of the interval
ranks, regardless of the size of the original kernel. -/
theorem isVectorBundleOfRank_quotientIntersection [Epi (quotientDiagonal U)] (h : U ≤ V)
    (hg : ∀ i, isVectorBundleOfRank Y (d i) (cokernel (ofLE _ _ (h i)))) :
    isVectorBundleOfRank Y (∑ i, d i) (cokernel (ofLE _ _ (iInf_mono h))) :=
  (isVectorBundleOfRank Y _).prop_of_iso (quotientIntersectionIso h).symm
    (isVectorBundleOfRank_product hg)

omit [Fintype I] in
/-- The inclusion of the two kernels remains injective after arbitrary base change.
This concerns the inclusion into the larger kernel, not into the ambient module. -/
theorem mono_pullback_ofLE_iInf_of_epi [Finite I] [Epi (quotientDiagonal U)] (h : U ≤ V)
    (hg : ∀ i, isFiniteLocallyFree Y (cokernel (ofLE _ _ (h i)))) (g : T ⟶ Y) :
    Mono ((pullback g).map (ofLE _ _ (iInf_mono h))) :=
  (shortExact_map_pullback_of_isFiniteLocallyFree_X₃ g
    (TauCeti.cokernelSequence_shortExact _)
    ((isFiniteLocallyFree Y).prop_of_iso (quotientIntersectionIso h).symm
      ((isFiniteLocallyFree Y).prop_product hg))).mono_f

/-- Enlarge every subobject by a bundle. The rank of the common kernel
increases by exactly the total rank added. -/
theorem HasDiagonalRank.of_le (hu : HasDiagonalRank U r) (h : U ≤ V)
    (hg : ∀ i, isVectorBundleOfRank Y (d i) (cokernel (ofLE _ _ (h i)))) :
    HasDiagonalRank V (r + ∑ i, d i) := by
  have := hu.epi
  exact ⟨epi_quotientDiagonal_of_le h,
    isVectorBundleOfRank_X₂_of_shortExact
      (TauCeti.cokernelSequence_shortExact (ofLE _ _ (iInf_mono h))) hu.rank
      (isVectorBundleOfRank_quotientIntersection h hg)⟩

omit [Fintype I] in
/-- For an epic diagonal the image of the kernel is the new kernel. Thus it
suffices to check injectivity of this single inclusion for base change. -/
theorem HasDiagonalRank.baseChange [Finite I] (hu : HasDiagonalRank U r) (g : T ⟶ Y)
    (hm : Mono ((pullback g).map (⨅ i, U i : Subobject M).arrow)) :
    HasDiagonalRank (fun i ↦ pulled g (U i)) r := by
  have := hu.epi
  refine ⟨epi_quotientDiagonal_pulled U g, ?_⟩
  have he : pulled g (⨅ i, U i) = ⨅ i, pulled g (U i) := by
    simp only [pulled_eq_imageSubobject]
    exact (preservesIntersection_iff U).mp
      (preservesIntersection_of_epi_quotientDiagonal U) g
  exact (isVectorBundleOfRank T r).prop_of_iso (pulledInfIso g he hm)
    (isVectorBundleOfRank_pullback g hu.rank)

namespace Filtration

variable {P : I → ℤ → Subobject M} {l c : I → ℤ}

/-- The direct product of the interval bundles between two cuts. -/
theorem interval_product_rank (ha : ∀ i, Antitone (P i)) (h : l ≤ c)
    (hg : ∀ i, ∀ n ∈ Finset.Ico (l i) (c i), isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank Y (∑ i, (c i - l i).toNat * d i)
      (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (h i)))) :=
  isVectorBundleOfRank_product fun i ↦ interval_rank (ha i) (d i) (hg i) (h i)

end Filtration

open Filtration

/-- Lower a cut by possibly different distances in different filtrations.
Only the crossed grades need to have the indicated ranks. -/
theorem HasDiagonalRank.lower {P : I → ℤ → Subobject M} {l c : I → ℤ}
    (hc : HasDiagonalRank (fun i ↦ P i (c i)) r) (ha : ∀ i, Antitone (P i)) (h : l ≤ c)
    (hg : ∀ i, ∀ n ∈ Finset.Ico (l i) (c i), isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    HasDiagonalRank (fun i ↦ P i (l i)) (r + ∑ i, (c i - l i).toNat * d i) :=
  hc.of_le (fun i ↦ ha i (h i)) fun i ↦ interval_rank (ha i) (d i) (hg i) (h i)

end AlgebraicGeometry.Scheme.Modules
