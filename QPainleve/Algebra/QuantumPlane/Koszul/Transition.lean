/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumPlane.Koszul.Basic

/-!
# Comparing powered resolutions of the quantum origin

Increasing the two exponents independently gives maps from the larger
rectangle to the smaller one. Lift these quotient maps to the free
resolutions. In degree two the correction factor depends on the target
exponent of `x` and the increment of the exponent of `y`.
-/

public noncomputable section

open TauCeti LinearMap

namespace TauCeti.QuantumPlane

section Comparison

variable {R : Type*} [CommSemiring R] (q : R) (m n r s : ℕ)

local notation "A" => QuantumPlane q
local notation "X" => x q
local notation "Y" => y q

/-- On equations multiply by the extra powers on their respective axes. -/
def koszulMapOne : A × A →ₗ[A] A × A :=
  (mulRight A (X ^ r)).prodMap (mulRight A (Y ^ s))

/-- On relations commute the extra power of `y` across the target power of `x`. -/
def koszulMapTwo : A →ₗ[A] A :=
  mulRight A (q ^ (m * s) • (X ^ r * Y ^ s))

@[simp] theorem koszulMapOne_apply (v : A × A) :
    koszulMapOne q r s v = (v.1 * X ^ r, v.2 * Y ^ s) := by rfl

@[simp] theorem koszulMapTwo_apply (a : A) :
    koszulMapTwo q m r s a = q ^ (m * s) • (a * (X ^ r * Y ^ s)) := by
  rw [← mul_smul_comm]
  rfl

/-- The comparison in degree zero is the identity. -/
theorem koszulOne_comp_mapOne :
    koszulOne q m n ∘ₗ koszulMapOne q r s = koszulOne q (m + r) (n + s) := by
  apply LinearMap.ext
  intro v
  simp only [comp_apply, koszulOne_apply, koszulMapOne_apply, mul_assoc,
    Nat.add_comm m r, Nat.add_comm n s, pow_add]

private theorem mapTwo_mul_x (a : A) :
    koszulMapTwo q m r s a * X ^ m = a * X ^ (m + r) * Y ^ s := by
  rw [koszulMapTwo_apply, smul_mul_assoc, Nat.add_comm m r, pow_add, mul_assoc a,
    mul_assoc a _ (Y ^ s), mul_assoc (X ^ r) _ (Y ^ s),
    mul_assoc (X ^ r), x_pow_mul_y_pow _ m s, mul_smul_comm, mul_smul_comm]

@[simp] theorem koszulMapOne_zero : koszulMapOne q 0 0 = LinearMap.id := by
  apply LinearMap.ext
  intro v
  simp

@[simp] theorem koszulMapTwo_zero : koszulMapTwo q m 0 0 = LinearMap.id := by
  apply LinearMap.ext
  intro a
  simp

/-- Successive comparisons on equations add their increments. -/
theorem koszulMapOne_comp (r' s' : ℕ) :
    koszulMapOne q r s ∘ₗ koszulMapOne q r' s' = koszulMapOne q (r + r') (s + s') := by
  apply LinearMap.ext
  intro v
  simp only [comp_apply, koszulMapOne_apply, mul_assoc,
    Nat.add_comm r r', Nat.add_comm s s', pow_add]

/-- The twisted comparison on relations is functorial in both bounds. -/
theorem koszulMapTwo_comp (r' s' : ℕ) :
    koszulMapTwo q m r s ∘ₗ koszulMapTwo q (m + r) r' s' =
      koszulMapTwo q m (r + r') (s + s') := by
  apply LinearMap.ext
  intro a
  apply isRightRegular_x_pow q m
  change koszulMapTwo q m r s (koszulMapTwo q (m + r) r' s' a) * X ^ m = _
  rw [mapTwo_mul_x, mapTwo_mul_x]
  change _ = koszulMapTwo q m (r + r') (s + s') a * X ^ m
  rw [mapTwo_mul_x, Nat.add_assoc, mul_assoc, ← pow_add, Nat.add_comm s' s]

end Comparison

variable {R : Type*} [CommRing R] (q : R) (m n r s : ℕ)

local notation "A" => QuantumPlane q
local notation "X" => x q
local notation "Y" => y q

/-- Compatibility on relations. After the second coordinates agree, vanishing
of the composites reduces the first coordinate to cancellation. -/
theorem koszulTwo_comp_mapTwo :
    koszulTwo q m n ∘ₗ koszulMapTwo q m r s =
      koszulMapOne q r s ∘ₗ koszulTwo q (m + r) (n + s) := by
  have hz : koszulOne q m n ∘ₗ (koszulTwo q m n ∘ₗ koszulMapTwo q m r s) =
      koszulOne q m n ∘ₗ (koszulMapOne q r s ∘ₗ koszulTwo q (m + r) (n + s)) := by
    rw [← comp_assoc, ← comp_assoc,
      koszulOne_comp_mapOne, koszulOne_comp_koszulTwo, koszulOne_comp_koszulTwo, zero_comp]
  apply LinearMap.ext
  intro a
  have hs : ((koszulTwo q m n ∘ₗ koszulMapTwo q m r s) a).2 =
      ((koszulMapOne q r s ∘ₗ koszulTwo q (m + r) (n + s)) a).2 := by
    simp only [comp_apply, koszulTwo_apply, koszulMapOne_apply, mapTwo_mul_x]
    exact (neg_mul (a * X ^ (m + r)) (Y ^ s)).symm
  refine Prod.ext (isRightRegular_x_pow q m ?_) hs
  have he := DFunLike.congr_fun hz a
  rw [comp_apply, comp_apply (koszulOne q m n),
    koszulOne_apply, koszulOne_apply, hs] at he
  exact add_right_cancel he

/-- On the cokernel the comparison truncates the monomial basis to the smaller rectangle. -/
theorem factor_rectangleBasis (q : Rˣ) {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n')
    (i : Fin n') (j : Fin m') :
    Submodule.factor (rectangleIdeal_le q hm hn) (rectangleBasis q m' n' (i, j)) =
      if h : i.val < n ∧ j.val < m then rectangleBasis q m n (⟨i, h.1⟩, ⟨j, h.2⟩)
      else 0 := by
  rw [rectangleBasis_apply, Submodule.factor_mk]
  split
  · rw [rectangleBasis_apply]
  · apply mkQ_monomial_eq_zero
    omega

end TauCeti.QuantumPlane
