/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.Basic

/-!
# Coefficients and weighted degrees of Weil divisors

A positive coefficient allows one copy of the corresponding prime divisor to be removed
from an effective Weil divisor. Partial weighted sums give lower bounds for the
degree when the omitted coefficients and weights are nonnegative.
-/

public section

namespace TauCeti.AlgebraicGeometry.WeilDivisor

/-- Reindexing Weil divisors by a bijection preserves all coefficients. -/
theorem pullback_bijective {α β : Type*} {f : α → β} (hf : Function.Bijective f) :
    Function.Bijective (pullback hf.1) :=
  ⟨Function.LeftInverse.injective (g := pushforward f)
    (fun D ↦ pushforward_pullback_of_support_subset hf.1 D fun p _ ↦ hf.2 p),
    fun D ↦ ⟨_, pullback_pushforward hf.1 D⟩⟩

/-- A point of positive coefficient contributes at least one copy of its prime divisor
to a nonnegative Weil divisor. -/
theorem single_one_le_of_coeff_pos {X : Type*} {D : WeilDivisor X} (hD : 0 ≤ D)
    {p : X} (hp : 0 < D p) : Finsupp.single p 1 ≤ D := by
  classical
  intro q
  rcases eq_or_ne q p with rfl | hq
  · rw [Finsupp.single_eq_same]
    omega
  · simpa only [Finsupp.single_eq_of_ne hq, zero_apply] using hD q

/-- A partial weighted sum bounds the degree from below if the coefficients and
weights are nonnegative on the omitted support. Both may be signed inside the set. -/
theorem sum_coeff_mul_le_weightedDegree {X : Type*} {w : X → ℤ}
    (D : WeilDivisor X) (s : Finset X) (hw : ∀ x ∈ D.support, x ∉ s → 0 ≤ w x)
    (hout : ∀ x ∉ s, 0 ≤ D.coeff x) :
    ∑ x ∈ s, D.coeff x * w x ≤ weightedDegree w D := by
  classical
  rw [weightedDegree_apply]
  calc
    _ ≤ ∑ x ∈ s ∪ D.support, D x * w x :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun x hx hx' ↦
        mul_nonneg (hout x hx') (hw x ((Finset.mem_union.mp hx).resolve_left hx') hx')
    _ = _ := (Finsupp.sum_of_support_subset D Finset.subset_union_right
      (fun x n ↦ n * w x) (fun _ _ ↦ zero_mul _)).symm

end TauCeti.AlgebraicGeometry.WeilDivisor
