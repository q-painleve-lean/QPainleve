/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.DifferenceEquation.CyclicBlock
import QPainleve.Data.ZMod.CyclicGauge
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.ZMod.FinEquiv
import QPainleve.Data.ZMod.IntCast
import Mathlib.Algebra.Order.Floor.BigOperators

/-!
# Shifting the lattice of a cyclic block

A shift by `h` followed by a constant diagonal change of basis is a cyclic
monomial matrix of step `h`. We solve the rescaled matrix equation with this
change of basis, including the normalization at any chosen residue.
-/

public section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.LaurentSeries

variable {m : ℕ} [NeZero m]

section

variable {G : Type*} [CommGroup G] (p : G) (a h : ℤ) (u : ZMod m → G)

/-- The unit factors in the consecutive basis starting at the signed exponent `h`.
The original weights are translated, and each wrap contributes one dilation factor. -/
def shiftedWeights (p : G) (h : ℤ) (u : ZMod m → G) (i : ZMod m) : G :=
  u (i + h) * p ^ ((h + i.val) / m)

/-- The cyclic product, hence the endpoint label, is multiplied by `p^h`. -/
@[simp] theorem prod_shiftedWeights :
    ∏ i, shiftedWeights p h u i = (∏ i, u i) * p ^ h := by
  simp only [shiftedWeights, Finset.prod_mul_distrib, Finset.prod_zpow_eq_zpow_sum]
  rw [show ∏ i, u (i + h) = ∏ i, u i from Equiv.prod_comp (Equiv.addRight (h : ZMod m)) u,
    ZMod.sum_val_eq_sum_range (fun i ↦ (h + i) / (m : ℤ)),
    Int.sum_range_add_ediv h (NeZero.pos m)]

omit [NeZero m] in
/-- The arrow out of `i` acquires one factor of `p` per wrap. -/
theorem shiftedWeights_apply (i : ZMod m) :
    shiftedWeights p h u i = u (i + h) * p ^ ((h + i.val) / m) := by rfl

@[simp] theorem shiftedWeights_zero : shiftedWeights p 0 u = u := by
  funext i
  have hi : (i.val : ℤ) / m = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast i.val_lt)
  rw [shiftedWeights_apply, Int.cast_zero, add_zero, zero_add, hi, zpow_zero, mul_one]

@[simp] theorem shiftedWeights_shiftedWeights :
    shiftedWeights p h (shiftedWeights p a u) = shiftedWeights p (h + a) u := by
  funext i
  simp only [shiftedWeights_apply, ← zpow_add, mul_assoc, ZMod.ediv_add_val_add_ediv,
    Int.cast_add, add_assoc]

end

variable {R : Type*} [CommSemiring R] (p : Rˣ) (a h : ℤ) (u v g : ZMod m → Rˣ)

/-- Composition adds lattice shifts. Dilation acts on the second factor before the
two shifts are composed. -/
theorem mul_map_cyclicMonomialMatrix :
    cyclicMonomialMatrix a u * (cyclicMonomialMatrix h g).map (rescale p) =
      cyclicMonomialMatrix (h + a) (shiftedWeights p h u * g) := by
  ext i j : 2
  simp only [Matrix.mul_apply, cyclicMonomialMatrix_apply, Matrix.map_apply,
    apply_ite (rescale p), map_zero, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, rescale_single, ite_mul, zero_mul, single_mul_single,
    ZMod.ediv_add_val_add_ediv, Int.cast_add, add_assoc, shiftedWeights, Pi.mul_apply,
    Units.val_mul, mul_assoc]

/-- The entry at the translated index is the input times the arrow monomial. -/
@[simp] theorem cyclicMonomialMatrix_mulVec_apply_add (x : ZMod m → R⸨X⸩) (i : ZMod m) :
    (cyclicMonomialMatrix h g).mulVec x (i + h) =
      single ((h + i.val) / m) (g i : R) * x i := by
  simp [Matrix.mulVec, dotProduct, cyclicMonomialMatrix_apply]

/-- Without dilation the arrow constants compose by ordinary translated multiplication. -/
theorem cyclicMonomialMatrix_mul :
    cyclicMonomialMatrix a u * cyclicMonomialMatrix h g =
      cyclicMonomialMatrix (h + a) (fun i ↦ u (i + (h : ZMod m)) * g i) := by
  have he := mul_map_cyclicMonomialMatrix (1 : Rˣ) a h u g
  have hr : ⇑(rescale (1 : Rˣ)) = id := by ext x : 1; simp
  rw [hr, Matrix.map_id] at he
  rw [he]
  congr 1
  funext i
  simp [shiftedWeights_apply]

/-- A scalar Laurent monomial translates the cyclic exponent by a
multiple of the rank and multiplies each arrow by the same coefficient. -/
theorem single_smul_cyclicMonomialMatrix (k a : ℤ) (c : Rˣ) (u : ZMod m → Rˣ) :
    single k (c : R) • cyclicMonomialMatrix a u =
      cyclicMonomialMatrix (a + k * m) (fun j ↦ c * u j) := by
  ext i j : 2
  rw [Matrix.smul_apply, cyclicMonomialMatrix_apply, cyclicMonomialMatrix_apply,
    add_right_comm a (k * m), Int.add_mul_ediv_right _ _ (by exact_mod_cast NeZero.ne m)]
  simp [smul_eq_mul, mul_ite, single_mul_single, add_comm k]

@[simp] theorem cyclicMonomialMatrix_zero_one :
    cyclicMonomialMatrix 0 (1 : ZMod m → Rˣ) = 1 := by
  ext i j : 2
  have hj : (j.val : ℤ) / m = 0 :=
    Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast j.val_lt)
  rw [cyclicMonomialMatrix_apply, zero_add, hj]
  simp [Matrix.one_apply, single_zero_one]

/-- A cyclic matrix remembers each individual arrow weight. -/
theorem cyclicMonomialMatrix_injective :
    Function.Injective (cyclicMonomialMatrix a (R := R) (m := m)) := by
  intro x y he
  funext j
  have hj := congrArg (fun M ↦ M (j + (a : ZMod m)) j) he
  simp only [cyclicMonomialMatrix_apply_add] at hj
  exact Units.ext (single_injective _ hj)

/-- The horizontal change of basis equation is equivalent to one relation per arrow,
with the dilation applied to the change of basis on the source side. -/
theorem cyclicGauge_iff :
    cyclicMonomialMatrix a u * (cyclicMonomialMatrix h g).map (rescale p) =
      cyclicMonomialMatrix h g * cyclicMonomialMatrix a v ↔
      ∀ i, g (i + a) * v i = shiftedWeights p h u i * g i := by
  rw [cyclicMonomialMatrix_mul, mul_map_cyclicMonomialMatrix, add_comm a h,
    (cyclicMonomialMatrix_injective _).eq_iff, eq_comm, funext_iff]
  rfl

/-- A horizontal lattice shift forces the label relation even for a nonprimitive step. -/
theorem prod_eq_of_cyclicGauge
    (hg : cyclicMonomialMatrix a u * (cyclicMonomialMatrix h g).map (rescale p) =
      cyclicMonomialMatrix h g * cyclicMonomialMatrix a v) :
    ∏ i, v i = (∏ i, u i) * p ^ h := by
  simpa only [prod_shiftedWeights] using
    ZMod.prod_eq_of_cyclicGauge ((cyclicGauge_iff p a h u v g).mp hg)

/-- For a primitive step the label relation suffices for an unnormalized gauge. -/
theorem exists_cyclicGauge_iff (ha : IsUnit (a : ZMod m)) :
    (∃ d : ZMod m → Rˣ,
      cyclicMonomialMatrix a u * (cyclicMonomialMatrix h d).map (rescale p) =
        cyclicMonomialMatrix h d * cyclicMonomialMatrix a v) ↔
      ∏ i, v i = (∏ i, u i) * p ^ h := by
  simp only [cyclicGauge_iff, ZMod.exists_cyclicGauge_iff ha, prod_shiftedWeights]

/-- A constant diagonal correction to the lattice shift exists uniquely with a specified
value at one residue if and only if the new label is the old label times `p^h`.
The matrices are invertible by `TauCeti.LaurentSeries.isUnit_cyclicMonomialMatrix`. -/
theorem existsUnique_cyclicGauge_iff (ha : IsUnit (a : ZMod m)) (b : ZMod m) (t : Rˣ) :
    (∃! d : ZMod m → Rˣ, d b = t ∧
      cyclicMonomialMatrix a u * (cyclicMonomialMatrix h d).map (rescale p) =
        cyclicMonomialMatrix h d * cyclicMonomialMatrix a v) ↔
      ∏ i, v i = (∏ i, u i) * p ^ h := by
  simp only [cyclicGauge_iff, ZMod.existsUnique_cyclicGauge_iff ha, prod_shiftedWeights]

/-- The basis change carries every filtration step to the one shifted by `h/m`.
In particular the integral lattice goes to the lattice of index `h`. -/
theorem bijOn_cyclicMonomialMatrix_mulVec (c : ℚ) :
    Set.BijOn (cyclicMonomialMatrix h g).mulVec
      (weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) c)
      (weightedLattice R R (fun i : ZMod m ↦ (i.val : ℚ) / m) (c + (h : ℚ) / m)) := by
  have he : (cyclicMonomialMatrix h g).mulVec =
      ⇑((Equiv.addRight (h : ZMod m)).monomialRescaleEquiv
        (fun i ↦ (h + i.val) / m) g (fun _ ↦ 1)) := by
    funext x j
    obtain ⟨i, rfl⟩ := (Equiv.addRight (h : ZMod m)).surjective j
    rw [Equiv.monomialRescaleEquiv_apply_apply, Equiv.coe_addRight,
      cyclicMonomialMatrix_mulVec_apply_add]
    simp
  rw [he]
  apply Equiv.bijOn_monomialRescaleEquiv
  exact ZMod.ediv_add_val_div h

end QPainleve.LaurentSeries
