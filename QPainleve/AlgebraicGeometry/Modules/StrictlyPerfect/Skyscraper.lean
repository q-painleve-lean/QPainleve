/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.StrictlyPerfect.Support
public import QPainleve.AlgebraicGeometry.Modules.Skyscraper.Stalk

/-! # Rank and first Chern class of a point in codimension at least two -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry

universe u

open DerivedCategory Order

namespace AlgebraicGeometry.Scheme.Modules

universe w

variable {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]

/-- Every specialization of a point has at least its codimension. This applies
to the support of a residue skyscraper, even at a nonclosed point. -/
theorem le_coheight_of_mem_cohomologySupport_of_iso_skyscraperResidueField
    {K : DerivedCategory X.Modules} {x y : X} {i : ℤ}
    (e : K ≅ (singleFunctor X.Modules i).obj (skyscraperResidueField x))
    (hy : y ∈ cohomologySupport K) : coheight x ≤ coheight y := by
  rw [cohomologySupport_eq_of_iso e, cohomologySupport_singleFunctor,
    stalkSupport_skyscraperResidueField, ← specializes_iff_mem_closure] at hy
  exact coheight_anti (show y ≤ x from hy)

namespace isStrictlyPerfect

variable [IsIntegral X] [IsNoetherian X]
    [∀ x : X, UniqueFactorizationMonoid (X.presheaf.stalk x)]
    {K : CochainComplex X.Modules ℤ}

/-- The virtual rank and determinant class both vanish for a complex supported
in codimension at least two. -/
theorem virtualRank_and_determinantClass_of_two_le_coheight
    (h : isStrictlyPerfect X K)
    (hs : ∀ x ∈ cohomologySupport (Q.obj K), 2 ≤ coheight x) :
    h.virtualRank = 0 ∧ h.determinantClass = 1 := by
  constructor
  · apply h.virtualRank_eq_zero_of_notMem_cohomologySupport (x := genericPoint X)
    intro hx
    have he := hs _ hx
    rw [coheight_eq_zero.mpr TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint] at he
    exact (by decide : ¬(2 : ℕ∞) ≤ 0) he
  · apply h.determinantClass_eq_one_of_forall_notMem_cohomologySupport
    exact fun p hp ↦ (by decide : ¬(2 : ℕ∞) ≤ 1) ((hs _ hp).trans p.property.le)

/-- Every strictly perfect representative of a shifted residue field in
codimension at least two has rank zero and trivial determinant. -/
theorem virtualRank_and_determinantClass_of_iso_skyscraperResidueField
    (h : isStrictlyPerfect X K) {x : X} (hx : 2 ≤ coheight x) {i : ℤ}
    (e : Q.obj K ≅ (singleFunctor X.Modules i).obj (skyscraperResidueField x)) :
    h.virtualRank = 0 ∧ h.determinantClass = 1 :=
  h.virtualRank_and_determinantClass_of_two_le_coheight fun _ hy ↦
    hx.trans (le_coheight_of_mem_cohomologySupport_of_iso_skyscraperResidueField e hy)

end isStrictlyPerfect

end AlgebraicGeometry.Scheme.Modules
