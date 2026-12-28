/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Crossing
public import QPainleve.Algebra.Ring.Periodic.Inversions

/-! # Removing one orbit from the inversions -/

public section

open Set Function

open scoped AddConstMap

namespace AddConstEquiv

variable {m : ℤ} (p : ℤ ≃+c[m, m] ℤ) {x y : ℤ}
    (hm : 1 < m) (hlt : x < y) (hxy : p x = p y + 1)

include hlt hxy

/-- After resolving the indicated descent the normalized inversions
are obtained by deleting exactly its representative. -/
theorem periodicInversions_swap :
    periodicInversions m (p.trans (periodicSwap hm (p y))) =
      periodicInversions m p \ {(x % m, y + (x % m - x))} := by
  ext ⟨s, t⟩
  simp only [mem_periodicInversions, trans_apply, mem_sdiff, mem_singleton_iff]
  by_cases hs : s ∈ Ico 0 m
  · by_cases ht : s < t
    · simp only [hs, ht, true_and, periodicSwap_descent_iff p hm hlt hxy ht,
        Int.normalized_pair_iff hs]
    · simp [ht]
  · simp [hs]

/-- One simultaneous adjacent swap at a descent decreases the number
of inversion orbits by precisely one. -/
theorem ncard_periodicInversions_swap :
    (periodicInversions m (p.trans (periodicSwap hm (p y)))).ncard + 1 =
      (periodicInversions m p).ncard := by
  rw [periodicInversions_swap p hm hlt hxy]
  have hpos : 0 < m := by omega
  exact ncard_sdiff_singleton_add_one
    ((mem_periodicInversions_emod_iff hpos p x y).mpr ⟨hlt, by omega⟩)
    (finite_periodicInversions (m := m)
      (fun i ↦ by dsimp only; rw [AddConstMapClass.map_add_const, add_sub_add_right_eq_sub]))

end AddConstEquiv
