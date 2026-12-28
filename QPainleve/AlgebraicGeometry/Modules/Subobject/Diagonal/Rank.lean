/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.VectorBundle.Product
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Basic
public import QPainleve.AlgebraicGeometry.VectorBundle.ShortExact
import QPainleve.CategoryTheory.Subobject.Diagonal.Restriction
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover

/-! # Kernel ranks under enlargement and base change of families of subobjects -/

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

/-- At a fixed cut one may check epimorphy and the rank of the intersection separately. -/
theorem hasDiagonalRank_iff [Finite I] :
    HasDiagonalRank U r ↔ Epi (quotientDiagonal U) ∧
      isVectorBundleOfRank Y r (⨅ i, U i : Subobject M) :=
  ⟨fun h ↦ ⟨h.epi, h.rank⟩, fun h ↦ ⟨h.1, h.2⟩⟩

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

/-- At a smaller family of steps, epimorphy of the diagonal suffices
to recover the rank from a known larger intersection and the intervals. -/
theorem HasDiagonalRank.of_ge (hv : HasDiagonalRank V r) (h : U ≤ V) (hu : Epi (quotientDiagonal U))
    (hg : ∀ i, isVectorBundleOfRank Y (d i) (cokernel (ofLE _ _ (h i)))) :
    HasDiagonalRank U (r - ∑ i, d i) :=
  ⟨hu, isVectorBundleOfRank_X₁_of_shortExact
    (TauCeti.cokernelSequence_shortExact (ofLE _ _ (iInf_mono h))) hv.rank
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

omit [Fintype I] in
/-- The diagonal rank can be checked on an open cover, without assuming
quasi-coherence of the ambient sheaf. -/
theorem hasDiagonalRank_iff_forall_openCover [Finite I] (𝒰 : Y.OpenCover) :
    HasDiagonalRank U r ↔ ∀ j, HasDiagonalRank (fun i ↦ pulled (𝒰.f j) (U i)) r := by
  have hp := Scheme.zariskiTopology_le_fpqcTopology _ 𝒰.mem_grothendieckTopology
  refine ⟨fun h j ↦ h.baseChange (𝒰.f j) (by infer_instance), fun h ↦ ?_⟩
  have hr (j) : isVectorBundleOfRank (𝒰.X j) r
      ((pullback (𝒰.f j)).obj (⨅ i, U i : Subobject M)) := by
    have hj := (h j).rank
    simp only [pulled_eq_imageSubobject, imageSubobject_mono] at hj
    exact (isVectorBundleOfRank _ _).prop_of_iso ((pullback (𝒰.f j)).mapInfIso U).symm hj
  have hf := (isFiniteLocallyFree_iff_forall_pullback 𝒰 (⨅ i, U i : Subobject M)).mpr
    fun j ↦ (isVectorBundleOfRank_iff.mp (hr j)).choose
  have := isQuasicoherent_of_isFiniteLocallyFree _ hf
  exact ⟨(epi_quotientDiagonal_iff_forall_pulled U 𝒰.f hp).mpr fun j ↦ (h j).epi,
    (isVectorBundleOfRank_iff_forall_pullback_of_mem_fpqcTopology 𝒰.f hp _ r).mpr hr⟩

end AlgebraicGeometry.Scheme.Modules
