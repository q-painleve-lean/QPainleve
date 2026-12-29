/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Amplitude
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Duality
import QPainleve.AlgebraicGeometry.Modules.Perfect.Bounded
import QPainleve.AlgebraicGeometry.Modules.CohomologySupport.Perfect

/-! # Lower cohomological bounds from maps out of closed points -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

variable [IsLocallyNoetherian X] (d : ℕ) (hK : isPerfect X K)

include hK

/-- At a regular closed point of dimension at most `d`, negative orthogonality
from the point rules out maps to that point above degree `d`. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_gt_of_isRegularLocalRing
    (hb : TStructure.t.plus K) {x : X} (hx : IsClosed ({x} : Set X))
    [IsRegularLocalRing (X.presheaf.stalk x)] (hd : ringKrullDim (X.presheaf.stalk x) ≤ d)
    (h : ∀ m : ℤ, m < 0 → Subsingleton (P x ⟶ K⟦m⟧))
    (n : ℤ) (hn : (d : ℤ) < n) :
    Subsingleton (K ⟶ (P x)⟦n⟧) := by
  have he := (IsRegularLocalRing.spanFinrank_maximalIdeal (R := X.presheaf.stalk x)).symm
  rw [he] at hd
  have hle := Nat.cast_le.mp hd
  exact (subsingleton_hom_to_iff_from_skyscraperResidueField_shift hx he hK hb n).mpr
    (h _ (by lia))

variable [CompactSpace X]
    (hd : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      IsRegularLocalRing (X.presheaf.stalk x) ∧ ringKrullDim (X.presheaf.stalk x) ≤ d)

include hd

private theorem point_vanishing
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧))
    (x : X) (hx : IsClosed ({x} : Set X)) (hxK : x ∈ cohomologySupport K) :
    ∀ n : ℤ, (d : ℤ) < n → Subsingleton (K ⟶ (P x)⟦n⟧) := by
  obtain ⟨hr, hdim⟩ := hd x hx hxK
  have hb := bounded_of_isPerfect_of_isCompact_cohomologySupport hK
    (isClosed_cohomologySupport hK).isCompact
  exact subsingleton_hom_skyscraperResidueField_shift_of_gt_of_isRegularLocalRing
    d hK hb.1 hx hdim (h x hx hxK)

/-- The lower bound from point objects does not require the support
to miss a point or the scheme to be irreducible. -/
theorem isGE_of_subsingleton_hom_from_skyscraperResidueField_shift_of_isRegularLocalRing
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (-(d : ℤ)) := by
  apply isGE_of_subsingleton_hom_skyscraperResidueField_shift hK
  rw [neg_neg]
  exact point_vanishing d hK hd h

/-- On an integral scheme with regular closed stalks on the support,
the lower bound improves by one precisely when the lowest possible
cohomology has a zero stalk. -/
theorem isGE_one_sub_iff_stalkSupport_ne_univ_of_isRegularLocalRing [IsIntegral X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (1 - (d : ℤ)) ↔
      ((homologyFunctor X.Modules (-(d : ℤ))).obj K).stalkSupport ≠ Set.univ := by
  rw [sub_eq_neg_add]
  apply isGE_succ_iff_stalkSupport_ne_univ_of_subsingleton_hom_skyscraperResidueField_shift hK
  rw [neg_neg]
  exact point_vanishing d hK hd h

end AlgebraicGeometry.Scheme.Modules
