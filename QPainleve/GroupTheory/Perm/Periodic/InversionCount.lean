/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.GroupTheory.Perm.Periodic.Crossing

/-! # Removing one orbit from the inversions -/

public section

open Set Function

namespace Equiv.Perm

variable {m : ℤ} {p : Equiv.Perm ℤ} {x y : ℤ}

private theorem normalized_pair_iff {s t : ℤ} (hs : s ∈ Ico 0 m) :
    (∃ d, m ∣ d ∧ s = x + d ∧ t = y + d) ↔
      (s, t) = (x % m, y + (x % m - x)) := by
  constructor
  · rintro ⟨d, hd, he, ht⟩
    have hg : x ≡ s [ZMOD m] := Int.modEq_iff_dvd.mpr (by rw [he, add_sub_cancel_left]; exact hd)
    rw [hg.eq, Int.emod_eq_of_lt hs.1 hs.2, Prod.mk.injEq]
    exact ⟨rfl, by omega⟩
  · rintro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨x % m - x, Int.modEq_iff_dvd.mp (by simp [Int.ModEq]), by omega, rfl⟩

variable (hp : Periodic (fun i ↦ p i - i) m) (hm : 1 < m) (hlt : x < y) (hxy : p x = p y + 1)

include hp hlt hxy

/-- After resolving the indicated descent the normalized inversions
are obtained by deleting exactly its representative. -/
theorem periodicInversions_swap :
    periodicInversions m (p.trans (periodicSwap hm (p y))) =
      periodicInversions m p \ {(x % m, y + (x % m - x))} := by
  ext ⟨s, t⟩
  simp only [mem_periodicInversions, trans_apply, mem_sdiff, mem_singleton_iff]
  by_cases hs : s ∈ Ico 0 m
  · by_cases ht : s < t
    · simp only [hs, ht, true_and, periodicSwap_descent_iff hp hm hlt hxy ht,
        normalized_pair_iff hs]
    · simp [ht]
  · simp [hs]

/-- One simultaneous adjacent swap at a descent decreases the number
of inversion orbits by precisely one. -/
theorem ncard_periodicInversions_swap :
    (periodicInversions m (p.trans (periodicSwap hm (p y)))).ncard + 1 =
      (periodicInversions m p).ncard := by
  rw [periodicInversions_swap hp hm hlt hxy]
  have hpos : 0 < m := by omega
  exact ncard_sdiff_singleton_add_one
    ((mem_periodicInversions_emod_iff hpos hp x y).mpr ⟨hlt, by omega⟩)
    (finite_periodicInversions hpos hp)

end Equiv.Perm
