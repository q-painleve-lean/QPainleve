/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.Group.ShiftProduct
public import Mathlib.Algebra.Algebra.Hom
public import TauCeti.Algebra.Ring.QPochhammer.Basic

/-!
# Signed mutation factors in the localized algebra

Write C for the invariant ratio p/X. The only required property of the
localization is that the entire orbit of 1 − C consists of units.
The ordered, unit-valued product supports the signed power identity in
a noncommutative algebra. In a commutative algebra its value is
`TauCeti.qPochhammerInt` with initial parameter q • C.
-/

public noncomputable section

open Int

namespace QPainleve.ToricQConnection

variable {R A : Type*} [Monoid R] [Monoid A] [Sub A] [MulAction R A]
    {q : Rˣ} {C : A}

/-- The product Gₙ, with exponents running from 1 to n for positive n.
For n negative the inverted factors start at exponent zero. -/
def mutationFactor (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C)) (n : ℤ) : Aˣ :=
  shiftProduct (fun i ↦ (h i).unit) n

variable (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C))

theorem mutationFactor_def (n : ℤ) :
    mutationFactor h n = shiftProduct (fun i ↦ (h i).unit) n := by rfl

@[simp] theorem mutationFactor_zero : mutationFactor h 0 = 1 :=
  shiftProduct_zero _

theorem mutationFactor_add_one (n : ℤ) :
    mutationFactor h (n + 1) = mutationFactor h n * (h (n + 1)).unit :=
  shiftProduct_add_one _ n

theorem mutationFactor_sub_one (n : ℤ) :
    mutationFactor h (n - 1) = mutationFactor h n * (h n).unit⁻¹ :=
  shiftProduct_sub_one _ n

@[simp] theorem mutationFactor_one : mutationFactor h 1 = (h 1).unit :=
  shiftProduct_one _

@[simp] theorem mutationFactor_neg_one : mutationFactor h (-1) = (h 0).unit⁻¹ :=
  shiftProduct_neg_one _

include h in
/-- Translating the origin of the orbit preserves invertibility. -/
theorem isUnit_sub_shift (u i : ℤ) : IsUnit (1 - q ^ i • (q ^ u • C)) := by
  rw [← mul_smul, ← zpow_add]
  exact h _

/-- The cocycle law for all signs. Translating C by qᵘ corresponds to
substituting q⁻ᵘ X in the second factor. -/
theorem mutationFactor_add (u v : ℤ) :
    mutationFactor h (u + v) = mutationFactor h u * mutationFactor (isUnit_sub_shift h u) v := by
  unfold mutationFactor
  rw [shiftProduct_add]
  congr 2
  funext i
  apply Units.ext
  simp [add_comm u, zpow_add, mul_smul]

variable {R A : Type*} [Monoid R] [Ring A] [MulAction R A]
    [SMulCommClass R A A] [IsScalarTower R A A]
    {q : Rˣ} {C : A} (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C))

/-- If F shifts X to qX, its inverse conjugates C to qC. The new
semilinear operator has this signed power formula in the unit group. -/
theorem zpow_mutation (F : Aˣ) (hf : (↑F⁻¹ : A) * C * F = q • C) (n : ℤ) :
    ((h 0).unit⁻¹ * F) ^ n = mutationFactor h (-n) * F ^ n := by
  have hc (i : ℤ) : F⁻¹ * (h i).unit * (F⁻¹)⁻¹ = (h (i + 1)).unit := by
    apply Units.ext
    simp only [Units.val_mul, IsUnit.unit_spec, inv_inv, mul_sub, mul_one, sub_mul, Units.inv_mul,
      Units.smul_def, mul_smul_comm, smul_mul_assoc, hf, zpow_add_one, Units.val_mul, mul_smul]
  rw [mutationFactor, shiftProduct_of_conj hc, inv_zpow, zpow_neg, inv_inv,
    mul_assoc, zpow_neg, inv_mul_cancel, mul_one, ← inv_zpow, mul_inv_rev, inv_inv]

variable {R A : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    {q : Rˣ} {C : A} (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C))

/-- Transport of the factors along an algebra homomorphism, in particular
under specialization to a local Laurent chart. -/
theorem map_mutationFactor {B : Type*} [Ring B] [Algebra R B]
    {F : Type*} [FunLike F A B] [AlgHomClass F R A B] (f : F) (n : ℤ)
    {D : B} (hf : f C = D) (h' : ∀ i : ℤ, IsUnit (1 - q ^ i • D)) :
    Units.map (f : A →* B) (mutationFactor h n) = mutationFactor h' n := by
  unfold mutationFactor
  rw [map_shiftProduct]
  congr 1
  funext i
  apply Units.ext
  simp [Units.smul_def, hf]

section Commutative

open TauCeti

variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]
    {q : Rˣ} {C : A}

private theorem pochhammerFactor_eq (i : ℤ) :
    1 - (q • C) * ↑((Units.map (algebraMap R A : R →* A) q) ^ i) = 1 - q ^ (i + 1) • C := by
  rw [← map_zpow, Units.coe_map, mul_comm, Units.smul_def, zpow_add_one, Units.smul_def,
    Units.val_mul, mul_smul, Algebra.smul_def (↑(q ^ i) : R)]
  rfl

/-- Inverting the entire orbit makes the shifted q-Pochhammer product
defined for every signed index. -/
theorem mem_qPochhammerIntDomain_of_mutation
    (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C)) (n : ℤ) :
    n ∈ qPochhammerIntDomain (q • C) (Units.map (algebraMap R A : R →* A) q) := by
  rw [mem_qPochhammerIntDomain]
  intro i _ _
  rw [pochhammerFactor_eq]
  exact h _

/-- The commutative mutation factor is the signed q-Pochhammer product.
The parameter q • C puts the first positive factor at exponent 1. -/
theorem coe_mutationFactor (h : ∀ i : ℤ, IsUnit (1 - q ^ i • C)) (n : ℤ) :
    (mutationFactor h n : A) =
      qPochhammerInt (q • C) (Units.map (algebraMap R A : R →* A) q) n
        (mem_qPochhammerIntDomain_of_mutation h n) := by
  let P (i : ℤ) := qPochhammerInt (q • C) (Units.map (algebraMap R A) q) i
    (mem_qPochhammerIntDomain_of_mutation h i)
  have step (i : ℤ) :
      (mutationFactor h (i + 1) : A) = P (i + 1) ↔ (mutationFactor h i : A) = P i := by
    unfold P
    rw [mutationFactor_add_one, Units.val_mul, IsUnit.unit_spec,
      qPochhammerInt_add_one (mem_qPochhammerIntDomain_of_mutation h i), pochhammerFactor_eq,
      (h _).mul_left_inj]
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ i _ ih => exact (step i).mpr ih
  | pred i _ ih => exact (step (i - 1)).mp (by simpa using ih)

end Commutative

end QPainleve.ToricQConnection
