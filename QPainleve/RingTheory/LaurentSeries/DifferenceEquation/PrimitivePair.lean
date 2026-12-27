/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.DifferenceEquation.PositiveWeight
import TauCeti.Data.ZMod.Units
import Mathlib.Data.Rat.Lemmas

/-!
# Twisted differences for pairs of primitive cyclic blocks

The slope decides whether a nonresonance test is needed. The two offsets used
for endpoint weights give nested cutoffs on each rectangular block.
-/

public section

open scoped LaurentSeries

namespace TauCeti.LaurentSeries

variable {R : Type*} [CommRing R] {m n : ℕ} [NeZero m] [NeZero n] {a b : ℤ}
  {u : ZMod m → Rˣ} {v : ZMod n → Rˣ} {q : Rˣ} {c : ℚ}

private theorem eq_of_primitive_slope (ha : IsUnit (a : ZMod m))
    (hb : IsUnit (b : ZMod n)) (h : (a : ℚ) / m = (b : ℚ) / n) :
    a = b ∧ m = n := by
  have he := Rat.div_int_inj (a := a) (c := b) (b := m) (d := n)
    (by exact_mod_cast NeZero.pos m) (by exact_mod_cast NeZero.pos n)
    (Int.isUnit_intCast_iff_gcd_eq_one.mp ha) (Int.isUnit_intCast_iff_gcd_eq_one.mp hb)
    (by push_cast; exact h)
  exact ⟨he.1, Int.ofNat_inj.mp he.2⟩

/-- For primitive shifts each block has a single orbit. Only equal slopes
need the orbit multiplier test. -/
def NonresonantPair (_ha : IsUnit (a : ZMod m)) (_hb : IsUnit (b : ZMod n))
    (u : ZMod m → Rˣ) (v : ZMod n → Rˣ) (q : Rˣ) (c : ℚ) : Prop :=
  (a : ℚ) / m = (b : ℚ) / n → ∀ d : ℤ, (m : ℚ) * c ≤ d →
    IsUnit (↑((∏ h, u h) * (∏ h, v h)⁻¹ * q ^ d) - (1 : R))

variable {ha : IsUnit (a : ZMod m)} {hb : IsUnit (b : ZMod n)}

theorem NonresonantPair.mono (h : NonresonantPair ha hb u v q c) {d : ℚ} (hd : c ≤ d) :
    NonresonantPair ha hb u v q d :=
  fun he k hk ↦ h he k ((mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg m)).trans hk)

/-- Shifting the weight convention does not change the nonresonance test:
equal primitive slopes force equal denominators. -/
theorem nonresonantPair_offset_iff (ν : ℚ) :
    NonresonantPair ha hb u v q (c + (ν / n - ν / m)) ↔ NonresonantPair ha hb u v q c := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := eq_of_primitive_slope ha hb he
    simp
  · simp [NonresonantPair, he]

/-- For either weight convention, the difference loses exactly the negative
part of the slope gap in the target lattice. -/
theorem NonresonantPair.bijOn_sub (h : NonresonantPair ha hb u v q c) (ν : ℚ) :
    let d := c + (ν / n - ν / m)
    Set.BijOn (fun X ↦ X - cyclicMatrixShift a b u v q X)
      (cyclicMatrixLattice R R m n d)
      (cyclicMatrixLattice R R m n (d + min 0 ((a : ℚ) / m - (b : ℚ) / n))) := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := eq_of_primitive_slope ha hb he
    simpa using bijOn_sub_cyclicMatrixShift_of_isUnit ha u v q c (h he)
  · intro d
    simpa only [cyclicMatrixShift_apply] using
      bijOn_sub_cyclicMonomialMatrix_mul_map_rescale_mul_inv a b u v q he d

/-- For the inverse twist the direction of the slope gap is reversed. -/
theorem NonresonantPair.bijOn_symm_sub (h : NonresonantPair ha hb u v q c) (ν : ℚ) :
    let d := c + (ν / n - ν / m)
    Set.BijOn (fun X ↦ (cyclicMatrixShift a b u v q).symm X - X)
      (cyclicMatrixLattice R R m n d)
      (cyclicMatrixLattice R R m n (d + min 0 ((b : ℚ) / n - (a : ℚ) / m))) := by
  by_cases he : (a : ℚ) / m = (b : ℚ) / n
  · obtain ⟨rfl, rfl⟩ := eq_of_primitive_slope ha hb he
    simpa using bijOn_symm_sub_cyclicMatrixShift_of_isUnit ha u v q c (h he)
  · exact bijOn_symm_sub_cyclicMatrixShift_of_ne a b u v q he _

/-- On input of weight at least c the inverse of the reverse difference
preserves the cutoff. The solution for the forward difference is its sum
with the input. -/
theorem NonresonantPair.exists_solution (h : NonresonantPair ha hb u v q c) (ν : ℚ)
    {Y : Matrix (ZMod m) (ZMod n) R⸨X⸩}
    (hy : Y ∈ cyclicMatrixLattice R R m n (c + (ν / n - ν / m))) :
    let T := cyclicMatrixShift a b u v q
    ∃! X, X ∈ cyclicMatrixLattice R R m n (c + (ν / n - ν / m)) ∧
      T.symm X - X = Y ∧ X + Y - T (X + Y) = Y := by
  intro T
  have ht := h.bijOn_symm_sub ν
  obtain ⟨X, hx, he⟩ := ht.surjOn (cyclicMatrixLattice_antitone R
    (add_le_of_nonpos_right (min_le_left _ _)) hy)
  refine ⟨X, ⟨hx, he, ?_⟩, fun Z hz ↦ ht.injOn hz.1 hx (hz.2.1.trans he.symm)⟩
  have he' : X + Y = T.symm X := by rw [← he]; exact add_sub_cancel _ _
  rw [he', T.apply_symm_apply]
  exact he

end TauCeti.LaurentSeries
