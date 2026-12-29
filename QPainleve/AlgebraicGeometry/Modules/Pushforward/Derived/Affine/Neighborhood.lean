/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Morphisms.AffineNeighborhood.Basic
public import QPainleve.AlgebraicGeometry.Modules.Pushforward.Derived.Excision
public import QPainleve.AlgebraicGeometry.Modules.Restriction.Homology
import QPainleve.Algebra.Homology.DerivedCategory.Homology.SingleDegree

/-! # Detection by direct image when the support has affine neighbourhoods -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry.Coherent

universe u v v'

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} [HasDerivedCategory.{v} X.Modules] [HasDerivedCategory.{v'} S.Modules]
    (f : X ⟶ S) {K : DerivedCategory X.Modules}

/-- Vanishing of an individual cohomology sheaf is detected by the
derived direct image if the support is locally contained in a relatively
affine open. A closed upper bound on the support suffices. -/
theorem isZero_homology_totalDirectImage_iff_of_hasLocallyAffineNeighborhood
    (hK : DQCoh X K) (h : f.HasLocallyAffineNeighborhood (closure (cohomologySupport K)))
    (n : ℤ) :
    IsZero ((homologyFunctor S.Modules n).obj (f.totalDirectImage.obj K)) ↔
      IsZero ((homologyFunctor X.Modules n).obj K) := by
  obtain ⟨B, hb, U, V, hu⟩ := h.exists_cover isClosed_closure
  let := fun s ↦ HasDerivedCategory.standard (B s).toScheme.Modules
  let := fun s ↦ HasDerivedCategory.standard (f ⁻¹ᵁ B s).toScheme.Modules
  rw [isZero_homology_iff_of_iSup_eq_top B hb,
    isZero_homology_iff_of_iSup_eq_top (fun s ↦ f ⁻¹ᵁ B s) (f.iSup_preimage_eq_top hb)]
  refine forall_congr' fun s ↦ ?_
  let := HasDerivedCategory.standard (U s).toScheme.Modules
  let := HasDerivedCategory.standard (V s).toScheme.Modules
  obtain ⟨hUV, hv, hd⟩ := hu s
  have hz : IsZero ((U s).ι.derivedRestrict.obj ((f ⁻¹ᵁ B s).ι.derivedRestrict.obj K)) := by
    rw [isZero_derivedRestrict_iff_disjoint_cohomologySupport, cohomologySupport_derivedRestrict,
      Scheme.Opens.range_ι]
    exact hd.mono_right (Set.preimage_mono subset_closure)
  exact ((homologyFunctor _ n).mapIso
    ((f.restrictTotalDirectImageIso (B s)).app K)).isZero_iff.trans
      ((f ∣_ B s).isZero_homology_totalDirectImage_iff_of_isZero_restrict hUV hz
        (DQCoh.restrict (V s).ι (DQCoh.restrict (f ⁻¹ᵁ B s).ι hK)) n)

variable
    (hK : DQCoh X K) (h : f.HasLocallyAffineNeighborhood (closure (cohomologySupport K)))

include hK h

/-- On this support, direct image commutes with cohomology. The comparison
is global even when different open charts are used to detect vanishing.
No quasi-compactness of the ambient morphism is needed. -/
theorem nonempty_homology_totalDirectImage_iso_of_hasLocallyAffineNeighborhood (n : ℤ) :
    Nonempty ((homologyFunctor S.Modules n).obj (f.totalDirectImage.obj K) ≅
      (pushforward f).obj ((homologyFunctor X.Modules n).obj K)) :=
  f.nonempty_homology_totalDirectImage_iso_of_support_bounds hK
    (fun _ hL hs i ↦ by
      simp only [isLE_iff, f.isZero_homology_totalDirectImage_iff_of_hasLocallyAffineNeighborhood
        hL (h.mono (closure_mono hs))]
      exact id) n

/-- A direct image with a prescribed single cohomology object is equivalent
to a presentation in the same degree by a sheaf with that direct image. -/
theorem nonempty_iso_singleFunctor_totalDirectImage_iff_of_hasLocallyAffineNeighborhood
    (n : ℤ) (L : S.Modules) :
    Nonempty (f.totalDirectImage.obj K ≅ (singleFunctor S.Modules n).obj L) ↔
      ∃ M, Nonempty ((pushforward f).obj M ≅ L) ∧
        Nonempty (K ≅ (singleFunctor X.Modules n).obj M) := by
  obtain ⟨e⟩ := f.nonempty_homology_totalDirectImage_iso_of_hasLocallyAffineNeighborhood hK h n
  exact (pushforward f).nonempty_iso_singleFunctor_iff_of_homology n
    (fun i _ ↦ f.isZero_homology_totalDirectImage_iff_of_hasLocallyAffineNeighborhood hK h i)
    e L

end AlgebraicGeometry.Scheme.Hom
