/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight
public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.Gauge.Weighted

/-! # Correcting a primitive cyclic Laurent matrix gauge -/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {S : Type*}

/-- For a single primitive block the nonresonance test on its allowed degrees
suffices, with no loss of precision. -/
theorem existsUnique_cyclic_gauge_correction [CommRing S] {m : ℕ} [NeZero m] {a : ℤ}
    (ha : IsUnit (a : ZMod m)) (u : ZMod m → Sˣ) (q : Sˣ) {c : ℚ} (hc : 0 < c)
    (h : ∀ d : ℤ, (m : ℚ) * c ≤ d → IsUnit (↑(q ^ d) - (1 : S)))
    {e : Matrix (ZMod m) (ZMod m) S⸨X⸩} (he : e ∈ cyclicMatrixLattice S S m m c) :
    ∃! v, v ∈ cyclicMatrixLattice S S m m c ∧ IsUnit (1 + v) ∧
      1 + v = (1 + e) * (1 + cyclicMatrixShift a a u u q v) := by
  let f (i : ZMod m) : ℚ := i.val / (m : ℚ)
  have heq : (fun i : ZMod m × ZMod m ↦ f i.1 - f i.2) = cyclicWeight m m :=
    (funext (cyclicWeight_apply m m)).symm
  have hh (d : ℚ) (hd : c ≤ d) :=
    bijOn_sub_cyclicMatrixShift_of_isUnit ha u u q d fun k hk ↦ by
      simpa using h k ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans hk)
  rw [cyclicMatrixLattice_eq_weightedMatrixLattice] at he
  have ht := existsUnique_weighted_gauge_correction f (cyclicWeight m m) hc
    (b := 0) (fun i ↦ by simp [cyclicWeight_apply, f])
    (cyclicMatrixShift a a u u q).toLinearMap.toAddMonoidHom (e := e) (by rwa [heq, add_zero])
    (fun d hd ↦ by rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice]; exact hh d hd)
  rw [heq, ← cyclicMatrixLattice_eq_weightedMatrixLattice] at ht
  exact ht

end TauCeti.LaurentSeries
