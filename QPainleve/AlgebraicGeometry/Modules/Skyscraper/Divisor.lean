/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Surface
public import QPainleve.AlgebraicGeometry.Modules.TorsionDivisor.Additive
public import TauCeti.AlgebraicGeometry.Noetherian
import QPainleve.AlgebraicGeometry.Modules.Perfect.Coherent

/-! # The obstruction in degree minus one on a surface -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

open Order

/-- On an integral Noetherian scheme with regular closed stalks of dimension
at most two on the support, suppose there are no negative maps from closed points to a
perfect complex,
degree minus two misses a point and degree minus one is torsion. The divisor of
degree minus one vanishes exactly when the complex has no negative cohomology. -/
theorem isGE_zero_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing
    [IsNoetherian X] [IsIntegral X] (hK : isPerfect X K)
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ 2)
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ)
    (ht : genericPoint X ∉ ((homologyFunctor X.Modules (-1)).obj K).stalkSupport)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE 0 ↔ ((homologyFunctor _ (-1)).obj K).torsionDivisorOrZero = 0 := by
  obtain ⟨hge, hp⟩ :=
    (forall_subsingleton_hom_from_skyscraperResidueField_shift_iff_of_isRegularLocalRing
      hK (isClosed_cohomologySupport hK).isCompact hd hs).mp h
  have := DCoh.mem_iff.mp (DCoh.of_isPerfect hK) (-1)
  have := DQCoh.mem_iff.mp (DQCoh.of_isPerfect hK) (-1)
  have hdim (x : X) (hx : IsClosed ({x} : Set X))
      (hs : x ∈ ((homologyFunctor X.Modules (-1)).obj K).stalkSupport) : coheight x ≤ 2 := by
    have hu := (hd x hx (mem_cohomologySupport_iff.mpr ⟨-1, hs⟩)).2
    rw [ringKrullDim_stalk_eq_coheight] at hu
    exact WithBot.coe_le_coe.mp hu
  rw [torsionDivisorOrZero_eq ht,
    ← isZero_iff_torsionDivisor_eq_zero_of_subsingleton_hom _ hdim ht hp]
  exact isGE_succ_iff_isZero_homology K (-1)

/-- Suppose there are no negative maps from closed points to a perfect complex,
degree minus two misses a point and degree minus one is torsion. The divisor of
degree minus one vanishes exactly when the complex has no negative cohomology. -/
theorem isGE_zero_iff_torsionDivisorOrZero_eq_zero_of_smooth_dim_le_two
    [CompactSpace X] [IsIntegral X] (k : Type u) [Field k] [X.Over (Spec (.of k))]
    [Smooth (X ↘ Spec (.of k))] [RelativeDimensionLE 2 (X ↘ Spec (.of k))]
    (hK : isPerfect X K)
    (hs : ((homologyFunctor X.Modules (-2)).obj K).stalkSupport ≠ Set.univ)
    (ht : genericPoint X ∉ ((homologyFunctor X.Modules (-1)).obj K).stalkSupport)
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    letI := isNoetherian_of_finiteType (X ↘ Spec (.of k))
    K.IsGE 0 ↔ ((homologyFunctor _ (-1)).obj K).torsionDivisorOrZero = 0 := by
  let f := X ↘ Spec (.of k)
  have := isNoetherian_of_finiteType f
  exact isGE_zero_iff_torsionDivisorOrZero_eq_zero_of_isRegularLocalRing hK
    (fun x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le 2 x) hs ht h

end AlgebraicGeometry.Scheme.Modules
