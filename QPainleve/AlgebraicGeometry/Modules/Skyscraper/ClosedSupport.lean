/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Bottom
public import QPainleve.AlgebraicGeometry.Modules.StalkSupport.ClosedPoints
public import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Basic

/-! # Closed points and the lowest cohomology sheaf -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

variable [IsLocallyNoetherian X] (a : ℤ) [K.IsGE (a - 1)]
    [((homologyFunctor X.Modules (a - 1)).obj K).IsQuasicoherent]

/-- At the bottom of a complex the points of `s` in its support test
whether the cohomology sheaf admits a nonzero map from a coherent sheaf
supported in `s`. No coherence in higher degrees is needed. -/
theorem forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_stalkSupport
    {s : Set X} (hs : s ⊆ closedPoints X) :
    (∀ x ∈ s, x ∈ cohomologySupport K →
      ∀ n : ℤ, n < a → Subsingleton (P x ⟶ K⟦n⟧)) ↔
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ s →
          Subsingleton (N ⟶ (homologyFunctor X.Modules (a - 1)).obj K) := by
  rw [subsingleton_hom_of_stalkSupport_subset_iff hs]
  constructor
  · intro h x hx
    by_cases hxs : x ∈ cohomologySupport K
    · exact (forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isGE
        (show IsClosed ({x} : Set X) from hs hx) a).mp
        (h x hx hxs)
    · let M := (homologyFunctor X.Modules (a - 1)).obj K
      have hn : x ∉ M.stalkSupport :=
        fun hxM ↦ hxs (mem_cohomologySupport_iff.mpr ⟨_, hxM⟩)
      have hz : IsZero ((linearStalkFunctor x).obj M) :=
        ModuleCat.isZero_iff_subsingleton.mpr
          (not_nontrivial_iff_subsingleton.mp (mt mem_stalkSupport.mpr hn))
      exact ⟨hz.eq_of_tgt⟩
  · intro h x hx _
    exact (forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isGE
        (show IsClosed ({x} : Set X) from hs hx) a).mpr
      (h x hx)

/-- In this range one may replace the point tests by testing every
coherent sheaf supported in `s`, in the same shifts. -/
theorem forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_forall_singleFunctor
    {s : Set X} (hs : s ⊆ closedPoints X) :
    (∀ x ∈ s, x ∈ cohomologySupport K →
      ∀ n : ℤ, n < a → Subsingleton (P x ⟶ K⟦n⟧)) ↔
      ∀ (N : X.Modules) [N.IsQuasicoherent] [N.IsFiniteType],
        N.stalkSupport ⊆ s →
          ∀ n < a, Subsingleton ((singleFunctor _ 0).obj N ⟶ K⟦n⟧) := by
  rw [forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_stalkSupport a hs]
  simp only [forall_subsingleton_hom_singleFunctor_shift_iff_of_isGE]

end AlgebraicGeometry.Scheme.Modules
