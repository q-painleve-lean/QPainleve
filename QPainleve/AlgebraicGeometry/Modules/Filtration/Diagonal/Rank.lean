/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Interval
public import QPainleve.AlgebraicGeometry.Modules.Subobject.Diagonal.Rank

/-! # Ranks of filtration intervals and propagation below a cut -/

public section

open CategoryTheory CategoryTheory.Subobject
open CategoryTheory.Limits hiding pullback

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {M : Y.Modules} {I : Type*}
    {r : ℕ} [Fintype I] {d : I → ℕ}

namespace Filtration

variable {P : I → ℤ → Subobject M} {l c : I → ℤ}

/-- The direct product of the interval bundles between two cuts. -/
theorem interval_product_rank (ha : ∀ i, Antitone (P i)) (h : l ≤ c)
    (hg : ∀ i, ∀ n ∈ Finset.Ico (l i) (c i), isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    isVectorBundleOfRank Y (∑ i, (c i - l i).toNat * d i)
      (∏ᶜ fun i ↦ cokernel (ofLE _ _ (ha i (h i)))) :=
  isVectorBundleOfRank_product fun i ↦ interval_rank (ha i) (d i) (hg i) (h i)

end Filtration

open Filtration

/-- Lower a cut by possibly different distances in different filtrations.
Only the crossed grades need to have the indicated ranks. -/
theorem HasDiagonalRank.lower {P : I → ℤ → Subobject M} {l c : I → ℤ}
    (hc : HasDiagonalRank (fun i ↦ P i (c i)) r) (ha : ∀ i, Antitone (P i)) (h : l ≤ c)
    (hg : ∀ i, ∀ n ∈ Finset.Ico (l i) (c i), isVectorBundleOfRank Y (d i)
      (cokernel (ofLE _ _ (ha i (Int.le_add_one (le_refl n)))))) :
    HasDiagonalRank (fun i ↦ P i (l i)) (r + ∑ i, (c i - l i).toNat * d i) :=
  hc.of_le (fun i ↦ ha i (h i)) fun i ↦ interval_rank (ha i) (d i) (hg i) (h i)

end AlgebraicGeometry.Scheme.Modules
