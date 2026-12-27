/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.Cyclic.Gauge
import QPainleve.Data.ZMod.IntCast

/-! # Degree coefficients in a cyclic Laurent block -/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

section Coefficients

variable {R : Type*} [Semiring R] {m : ℕ} [NeZero m]
local notation "V" => (ZMod m → R⸨X⸩)

omit [NeZero m] in
/-- Coefficient at degree s in the cyclic residue basis. -/
def degreeCoeff (R : Type*) [Semiring R] (m : ℕ) (s : ℤ) :
    (ZMod m → R⸨X⸩) →ₗ[R] R :=
  (HahnSeries.coeff.linearMap (s / (m : ℤ))).comp (LinearMap.proj (s : ZMod m))

omit [NeZero m] in
theorem degreeCoeff_apply (s : ℤ) (x : V) :
    degreeCoeff R m s x = (x (s : ZMod m)).coeff (s / m) := by rfl

omit [NeZero m] in
/-- A single component supported at the specified Laurent exponent has
only one possibly nonzero degree, even for rank zero. -/
@[simp] theorem degreeCoeff_pi_single_single (s k : ℤ) (r : R) :
    degreeCoeff R m k (Pi.single (s : ZMod m) (single (s / m) r)) =
      if k = s then r else 0 := by
  by_cases h : k = s
  · subst k
    simp [degreeCoeff_apply]
  simp only [h, ↓reduceIte, degreeCoeff_apply]
  by_cases he : (k : ZMod m) = s
  · have hd : k / (m : ℤ) ≠ s / m := fun hd ↦
      h (Int.ext_ediv_modEq hd ((ZMod.intCast_eq_intCast_iff k s m).mp he))
    simp [he, hd]
  · simp [Pi.single_eq_of_ne he]

/-- Recover any coefficient by combining its residue and Laurent exponent. -/
@[simp↓] theorem degreeCoeff_val_add_mul (i : ZMod m) (k : ℤ) (x : ZMod m → R⸨X⸩) :
    degreeCoeff R m (i.val + m * k) x = (x i).coeff k := by
  rw [degreeCoeff_apply, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.val_lt)]
  simp

/-- Coefficients jointly distinguish vectors without requiring subtraction. -/
theorem degreeCoeff_ext {x y : V}
    (h : ∀ s, degreeCoeff R m s x = degreeCoeff R m s y) : x = y := by
  funext i
  ext k
  rw [← degreeCoeff_val_add_mul, ← degreeCoeff_val_add_mul, h]

/-- A uniform lower bound on component orders gives a lower bound on cyclic degree. -/
theorem degreeCoeff_eq_zero_of_mem_lattice {N s : ℤ} {x : V}
    (hx : ∀ i, x i ∈ lattice R R N) (hs : s < m * N) : degreeCoeff R m s x = 0 := by
  rw [degreeCoeff_apply]
  exact (mem_lattice_iff ..).mp (hx _) _ <|
    (Int.ediv_lt_iff_lt_mul (by exact_mod_cast NeZero.pos m)).mpr (by rwa [mul_comm N])

theorem degreeCoeff_unitX (s k : ℤ) (x : V) :
    degreeCoeff R m (s + m * k) ((unitX ^ k : R⸨X⸩ˣ) • x) = degreeCoeff R m s x := by
  simp [degreeCoeff_apply, Units.smul_def, val_unitX_zpow, coeff_single_mul,
    Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]

end Coefficients

/-- A cyclic monomial matrix shifts the degree by `a`. Rescaling contributes the
corresponding power of the Laurent exponent. -/
theorem degreeCoeff_cyclicMonomialMatrix_mulVec {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
    (a : ℤ) (u : ZMod m → Rˣ) (p : Rˣ) (s : ℤ) (x : ZMod m → R⸨X⸩) :
    degreeCoeff R m (s + a) ((cyclicMonomialMatrix a u).mulVec (rescale p ∘ x)) =
      (↑(u s * p ^ (s / m : ℤ)) : R) * degreeCoeff R m s x := by
  have hd : (s + a) / (m : ℤ) = (a + (s : ZMod m).val) / m + s / m := by
    simpa using (ZMod.ediv_add_val_add_ediv a s (0 : ZMod m)).symm
  rw [degreeCoeff_apply, Int.cast_add, cyclicMonomialMatrix_mulVec_apply_add, coeff_single_mul,
    hd, add_sub_cancel_left, Function.comp_apply, coeff_rescale, Units.val_mul, mul_assoc,
    degreeCoeff_apply]

end QPainleve.LaurentSeries
