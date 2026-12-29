/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.FieldPoint
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Tor
public import QPainleve.Algebra.Homology.DerivedCategory.ModuleCat.PointAmplitude.Gap
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-! # Cohomological bounds from maps to shifted point modules -/

public section

open CategoryTheory Limits TauCeti TauCeti.DerivedDeRham DerivedCategory

universe u w

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]
  {K : DerivedCategory (ModuleCat.{u} R)}

namespace TauCeti.DerivedDeRham.IsPerfect

/-- The range of shifts admitting maps to closed points detects Tor amplitude,
with reversed signs for cohomological indexing. -/
theorem torAmplitude_iff_subsingleton_hom_singleFunctor_shift (hK : IsPerfect R K) (a b : ℤ) :
    torAmplitude (ModuleCat R) a b K ↔
      ∀ (I : Ideal R) [I.IsMaximal], ∀ n : ℤ, n < -b ∨ -a < n →
        Subsingleton (K ⟶ ((singleFunctor (ModuleCat R) 0).obj
          ((ModuleCat.restrictScalars (algebraMap R I.ResidueField)).obj
            (ModuleCat.of I.ResidueField I.ResidueField)))⟦n⟧) := by
  simp only [hK.torAmplitude_iff_forall_fieldHomologyRank_eq_zero,
    subsingleton_hom_singleFunctor_shift_iff_fieldHomologyRank_eq_zero, Set.mem_Icc]
  constructor
  · intro h I hI n hn
    exact h I (-n) (by lia)
  · intro h I hI i hi
    simpa using h I (-i) (by lia)

/-- Torsion in the lowest possible cohomology group improves the cohomological
lower bound by one, without changing the upper bound. -/
theorem isGE_succ_and_isLE_of_torAmplitude_of_isTorsion (hK : IsPerfect R K) {a b : ℤ}
    (h : torAmplitude (ModuleCat R) a b K)
    (ht : Module.IsTorsion R ((homologyFunctor (ModuleCat R) a).obj K)) :
    K.IsGE (a + 1) ∧ K.IsLE b := by
  obtain ⟨hl, hu⟩ := isGE_and_isLE_of_torAmplitude h
  refine ⟨(K.isGE_iff _).mpr ?_, hu⟩
  intro i hi
  rcases (Int.lt_add_one_iff.mp hi).eq_or_lt with rfl | hia
  · have := hK.isTorsionFree_homology_of_forall_fieldHomologyRank_prev_eq_zero i
      fun I _ ↦ (hK.torAmplitude_iff_forall_fieldHomologyRank_eq_zero i b).mp h I _
        fun hx ↦ (sub_one_lt i).not_ge hx.1
    exact ModuleCat.isZero_iff_subsingleton.mpr ht.subsingleton
  · exact (K.isGE_iff _).mp hl _ hia

/-- On an integral affine scheme, maps to closed points in the shift range
`[-b,-a]` and rank zero of `Hᵃ` confine ordinary cohomology to `[a+1,b]`.
In particular the range `[0,2]` for maps gives degrees `-1,0`. -/
theorem isGE_succ_and_isLE_of_subsingleton_hom_singleFunctor_shift_of_rank_eq_zero
    [IsDomain R] (hK : IsPerfect R K) (a b : ℤ)
    (h : ∀ (I : Ideal R) [I.IsMaximal], ∀ n : ℤ, n < -b ∨ -a < n →
      Subsingleton (K ⟶ ((singleFunctor (ModuleCat R) 0).obj
        ((ModuleCat.restrictScalars (algebraMap R I.ResidueField)).obj
          (ModuleCat.of I.ResidueField I.ResidueField)))⟦n⟧))
    (hr : Module.rank R ((homologyFunctor (ModuleCat R) a).obj K) = 0) :
    K.IsGE (a + 1) ∧ K.IsLE b :=
  hK.isGE_succ_and_isLE_of_torAmplitude_of_isTorsion
    ((hK.torAmplitude_iff_subsingleton_hom_singleFunctor_shift a b).mpr h)
    (Module.rank_eq_zero_iff_isTorsion.mp hr)

end TauCeti.DerivedDeRham.IsPerfect
