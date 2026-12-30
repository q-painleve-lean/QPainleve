/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
import TauCeti.AlgebraicGeometry.VectorBundle.Rank.Biproduct

/-! # Rank of a finite product of bundles -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The categorical product of a finite family of bundles of given ranks
is a vector bundle of their sum, including the empty product. -/
theorem isVectorBundleOfRank_product {Y : Scheme.{u}} {I : Type*} [Fintype I]
    {M : I → Y.Modules} {d : I → ℕ} (h : ∀ i, isVectorBundleOfRank Y (d i) (M i)) :
    isVectorBundleOfRank Y (∑ i, d i) (∏ᶜ M) := by
  choose hp hr using fun i ↦ isVectorBundleOfRank_iff.mp (h i)
  have he := (isFiniteLocallyFree Y).prop_product hp
  refine isVectorBundleOfRank_iff.mpr
    ⟨he, (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mpr fun x ↦ ?_⟩
  let E : I → FiniteLocallyFreeSheaf Y := fun i ↦ ⟨M i, hp i⟩
  exact (FiniteLocallyFreeSheaf.rank_apply_eq_sum_of_isBilimit (E := E)
    (F := ⟨_, he⟩) (biproduct.isBilimit M) (biproduct.isoProduct M).symm x).trans
    (Finset.sum_congr rfl fun i _ ↦ (FiniteLocallyFreeSheaf.isConstantRank_iff _ _).mp (hr i) x)

/-- Rank adds under finite biproducts. -/
theorem isVectorBundleOfRank_biproduct {Y : Scheme.{u}} {I : Type*} [Fintype I]
    {M : I → Y.Modules} {d : I → ℕ} (h : ∀ i, isVectorBundleOfRank Y (d i) (M i)) :
    isVectorBundleOfRank Y (∑ i, d i) (⨁ M) :=
  (isVectorBundleOfRank _ _).prop_of_iso (biproduct.isoProduct M).symm
    (isVectorBundleOfRank_product h)

/-- A finite sum of copies of a line bundle has rank the cardinality of the index. -/
theorem isVectorBundleOfRank_biproduct_invertible {Y : Scheme.{u}} (I : Type*) [Finite I]
    (L : InvertibleSheaf Y) :
    isVectorBundleOfRank Y (Nat.card I) (⨁ fun _ : I ↦ L.obj) := by
  let := Fintype.ofFinite I
  have h : isVectorBundleOfRank Y 1 L.obj := by
    rw [isVectorBundleOfRank_one]
    exact L.property
  simpa only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, Nat.card_eq_fintype_card]
    using isVectorBundleOfRank_biproduct (fun _ : I ↦ h)

end AlgebraicGeometry.Scheme.Modules
