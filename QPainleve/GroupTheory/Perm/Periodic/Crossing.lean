/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Swap
public import QPainleve.Algebra.Ring.Periodic.Inversions

/-! # The pairs crossed by a periodic adjacent swap -/

public section

open Function

open scoped AddConstMap

namespace AddConstEquiv

variable {m : ℤ} (p : ℤ ≃+c[m, m] ℤ) {x y s t : ℤ}

/-- For a fixed adjacent pair, the pairs whose order changes are
exactly its simultaneous translates. -/
theorem periodicSwap_cross_iff (hm : 1 < m) (hxy : p x = p y + 1) (hst : p t < p s) :
    periodicSwap hm (p y) (p s) < periodicSwap hm (p y) (p t) ↔
      ∃ d, m ∣ d ∧ s = x + d ∧ t = y + d := by
  rw [periodicSwap_inversion_iff hm _ hst]
  constructor
  · rintro ⟨he, h⟩
    have hd := he.symm.dvd
    refine ⟨_, hd, (EquivLike.injective p) ?_, (EquivLike.injective p) ?_⟩
    · rw [AddConstMapClass.map_add_of_dvd p _ hd, hxy]
      omega
    · rw [AddConstMapClass.map_add_of_dvd p _ hd]
      omega
  · rintro ⟨d, hd, rfl, rfl⟩
    rw [AddConstMapClass.map_add_of_dvd p _ hd, AddConstMapClass.map_add_of_dvd p _ hd]
    exact ⟨Int.modEq_iff_dvd.mpr (by simpa using hd.neg_right), by omega⟩

/-- Resolving a descent removes its whole orbit from the inversions
and preserves all other pairs. -/
theorem periodicSwap_descent_iff (hm : 1 < m) (hlt : x < y) (hxy : p x = p y + 1)
    (hst : s < t) :
    periodicSwap hm (p y) (p t) < periodicSwap hm (p y) (p s) ↔
      p t < p s ∧ ¬ ∃ d, m ∣ d ∧ s = x + d ∧ t = y + d := by
  have hn := (EquivLike.injective p).ne hst.ne
  rcases hn.lt_or_gt with he | he
  · rw [periodicSwap_cross_iff p hm hxy he]
    constructor
    · rintro ⟨d, -, ht, hs⟩
      omega
    · exact fun h ↦ False.elim (he.not_ge h.1.le)
  · rw [and_iff_right he, ← periodicSwap_cross_iff p hm hxy he, not_lt]
    exact ⟨le_of_lt, fun h ↦
      lt_of_le_of_ne h ((EquivLike.injective (periodicSwap hm (p y))).ne he.ne)⟩

end AddConstEquiv
