/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.WeightedLattice

/-!
# Diagonal operators on weighted lattices

The inverse coefficient multipliers need only be units in the allowed degrees.
-/

public section

open scoped LaurentSeries
open HahnSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R]

/-- An endomorphism diagonal in the entry and Laurent degree is bijective on a
weighted lattice if every diagonal factor in its support range is a unit. -/
theorem bijective_weightedLattice_of_diagonal {ι : Type*} (w : ι → ℚ) (c : ℚ)
    (F : Module.End R (weightedLattice R R w c)) (d : ι → ℤ → R)
    (hF : ∀ (x : weightedLattice R R w c) i k,
      ((F x).val i).coeff k = d i k * (x.val i).coeff k)
    (hd : ∀ i (k : ℤ), c ≤ (k : ℚ) + w i → IsUnit (d i k)) :
    Function.Bijective F := by
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    apply HahnSeries.ext
    funext k
    rcases lt_or_ge (k + w i) c with hk | hk
    · rw [(mem_weightedLattice_iff ..).mp x.property i k hk,
        (mem_weightedLattice_iff ..).mp y.property i k hk]
    apply (hd i k hk).mul_right_inj.mp
    rw [← hF, ← hF, he]
  · intro y
    let x (i : ι) : R⸨X⸩ :=
      ⟨fun k ↦ (Ring.inverse (d i k)) * (y.val i).coeff k,
        (y.val i).isPWO_support.mono fun k hk hy ↦ hk (by simp [hy])⟩
    have hx : x ∈ weightedLattice R R w c := by
      rw [mem_weightedLattice_iff]
      intro i k hk
      simp [x, (mem_weightedLattice_iff ..).mp y.property i k hk]
    refine ⟨⟨x, hx⟩, Subtype.ext ?_⟩
    funext i
    apply HahnSeries.ext
    funext k
    rw [hF]
    change d i k * (Ring.inverse (d i k) * (y.val i).coeff k) = _
    rcases lt_or_ge (k + w i) c with hk | hk
    · simp [(mem_weightedLattice_iff ..).mp y.property i k hk]
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (hd i k hk), one_mul]

end TauCeti.LaurentSeries
