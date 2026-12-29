/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Bounds
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Smooth.Basic
import QPainleve.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

/-! # Lower cohomological bounds on smooth schemes over a field -/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Coherent

universe u w

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}

local notation "P" x:arg =>
  (Functor.obj (singleFunctor X.Modules (0 : ℤ)) (skyscraperResidueField x))

variable (k : Type u) [Field k] [X.Over (Spec (.of k))] (d : ℕ)
    [SmoothOfRelativeDimension d (X ↘ Spec (.of k))] (hK : isPerfect X K)

include k d hK

variable [CompactSpace X]

/-- The lower bound from point objects does not require the support
to miss a point or the scheme to be irreducible. -/
theorem isGE_of_subsingleton_hom_from_skyscraperResidueField_shift_of_smoothOfRelativeDimension
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (-(d : ℤ)) := by
  let f := X ↘ Spec (.of k)
  have := SmoothOfRelativeDimension.smooth d f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact isGE_of_subsingleton_hom_from_skyscraperResidueField_shift_of_isRegularLocalRing
    d hK (fun x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le d x) h

/-- On an integral smooth scheme the lower bound improves by one
precisely when the lowest possible cohomology has a zero stalk. -/
theorem isGE_one_sub_iff_stalkSupport_ne_univ_of_smoothOfRelativeDimension [IsIntegral X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (1 - (d : ℤ)) ↔
      ((homologyFunctor X.Modules (-(d : ℤ))).obj K).stalkSupport ≠ Set.univ := by
  let f := X ↘ Spec (.of k)
  have := SmoothOfRelativeDimension.smooth d f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact isGE_one_sub_iff_stalkSupport_ne_univ_of_isRegularLocalRing
    d hK (fun x _ _ ↦ f.isRegularLocalRing_stalk_and_ringKrullDim_le d x) h

end AlgebraicGeometry.Scheme.Modules
