/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Bounds
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Smooth.Basic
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

/-- For a bounded-below perfect complex, negative orthogonality from a
closed point controls maps to that same point above the relative dimension. -/
theorem subsingleton_hom_skyscraperResidueField_shift_of_gt_of_smoothOfRelativeDimension
    (hb : TStructure.t.plus K) {x : X} (hx : IsClosed ({x} : Set X))
    (h : ∀ m : ℤ, m < 0 → Subsingleton (P x ⟶ K⟦m⟧))
    (n : ℤ) (hn : (d : ℤ) < n) :
    Subsingleton (K ⟶ (P x)⟦n⟧) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f d).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := isRegularLocalRing_stalk_of_smooth f x
  exact subsingleton_hom_skyscraperResidueField_shift_of_gt_of_isRegularLocalRing
    d hK hb hx (hd x hx).le h n hn

variable [CompactSpace X]

/-- The lower bound from point objects does not require the support
to miss a point or the scheme to be irreducible. -/
theorem isGE_of_subsingleton_hom_from_skyscraperResidueField_shift_of_smoothOfRelativeDimension
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (-(d : ℤ)) := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f d).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact isGE_of_subsingleton_hom_from_skyscraperResidueField_shift_of_isRegularLocalRing
    d hK (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) h

/-- On an integral smooth scheme the lower bound improves by one
precisely when the lowest possible cohomology has a zero stalk. -/
theorem isGE_one_sub_iff_stalkSupport_ne_univ_of_smoothOfRelativeDimension [IsIntegral X]
    (h : ∀ x : X, IsClosed ({x} : Set X) → x ∈ cohomologySupport K →
      ∀ n : ℤ, n < 0 → Subsingleton (P x ⟶ K⟦n⟧)) :
    K.IsGE (1 - (d : ℤ)) ↔
      ((homologyFunctor X.Modules (-(d : ℤ))).obj K).stalkSupport ≠ Set.univ := by
  let f := X ↘ Spec (.of k)
  obtain ⟨hf, hd⟩ := (smoothOfRelativeDimension_iff_ringKrullDim_stalk_eq f d).mp inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian f
  exact isGE_one_sub_iff_stalkSupport_ne_univ_of_isRegularLocalRing
    d hK (fun x hx _ ↦ ⟨isRegularLocalRing_stalk_of_smooth f x, (hd x hx).le⟩) h

end AlgebraicGeometry.Scheme.Modules
