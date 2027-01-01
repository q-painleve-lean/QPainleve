/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Character
public import QPainleve.ToricQConnection.Cyclic.Flag.Translate
import QPainleve.Algebra.QuantumTorus.OperatorAction
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Automorphism
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Rescale

/-!
# Boundary characters of the two cyclic end flags

The ambient action is written in positive coordinates. At infinity the
local variable is the inverse of the ambient coordinate. The extra shift
of the lattice by one local coordinate cancels the extra power of the
multiplier in the inverse boundary character.
-/

public noncomputable section

open scoped Pointwise
open LinearEquiv LinearMap.GeneralLinearGroup Submodule

namespace QPainleve

namespace IntegralTorus.Operators

open ToricQConnection

section

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {q : Rˣ}
    (A : Operators q (Module.End R M))

local notation "X" => (toLinearEquiv A.X)
local notation "F" => (toLinearEquiv A.F)

/-- At zero the normalized boundary operator removes the raw turn factor. -/
theorem characterAction_neg_fst (a m : ℤ) :
    A.characterAction (-a, m) = smulOfUnit (q ^ (-((a - 1) * (m - 1) / 2))) *
      (X ^ (-a) * F ^ m) := by
  rw [characterAction_eq_ordered, weight_neg_fst]

/-- At infinity the parity correction in the inverse character combines
with the ordered weight to contribute a full period. -/
theorem inv_characterAction_neg_neg (a m : ℤ) :
    (A.characterAction (-a, -m))⁻¹ = smulOfUnit (q ^ ((a - 1) * (m - 1) / 2 + m)) *
      ((X⁻¹) ^ (-a) * F ^ m) := by
  rw [characterAction_inv, show (-a, -m) = -(a, m) by rfl, ε_neg,
    neg_neg, characterAction_eq_ordered, inv_zpow, ← zpow_neg, neg_neg,
    ← mul_assoc, ← smulOfUnit_mul, ← zpow_add, ε_add_weight]

/-- At infinity a submodule is fixed by the ambient boundary character
exactly when it is fixed by the turn written in the inverse coordinate. -/
theorem characterAction_neg_neg_smul_eq_iff (a m : ℤ) (L : Submodule R M) :
    A.characterAction (-a, -m) • L = L ↔ ((X⁻¹) ^ (-a) * F ^ m) • L = L := by
  rw [characterAction_smul_eq_iff_neg, neg_neg, neg_neg, inv_zpow, ← zpow_neg, neg_neg]

end

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r m : ℕ}
    {a u v : ℤ} {q : Rˣ} {L : Submodule R M}

variable (A : Operators q (Module.End R M))

local notation "X" => (toLinearEquiv A.X)
local notation "F" => (toLinearEquiv A.F)
local notation "κ" => ((a - 1) * ((m : ℤ) - 1) / 2)

local notation "U" => (X ^ u * F ^ v)
local notation "V" => ((X⁻¹) ^ u * F ^ v)

section Zero

variable (t : Fin r → R) (d : Fin r → ℕ)

variable (c : HasCyclicStep (toLinearEquiv A.X) (toLinearEquiv A.F) m a u v L)

include c in
/-- In the zero chart the normalization of the monomial cancels the
turn factor at degree zero. -/
theorem hasCyclicFlag_zero_iff (C : Fin (r + 1) → Submodule R M) :
    HasCyclicFlag q X F m a u v t d L C ↔
      IsScalarFlag (A.lift (Z q (-a, m))) t d (U • L) L C := by
  rw [← characterAction_toLinearMap, characterAction_neg_fst]
  let G := X ^ (-a) * F ^ (m : ℤ)
  have he : (smulOfUnit (q ^ (-κ)) * G).toLinearMap =
      (↑(q ^ (-κ)) : R) • G.toLinearMap := rfl
  rw [he, ← isScalarFlag_smul_iff (q ^ κ), smul_smul, ← Units.val_mul, ← zpow_add,
    add_neg_cancel, zpow_zero, Units.val_one, one_smul]
  exact ⟨fun h ↦ h.flag, fun h ↦ ⟨A.F_mul_X, c, h⟩⟩

/-- At zero the ambient degree `n` is the local degree `n`.
The Z-character on that refinement has values `q ^ n * t i`. -/
def zeroScalarFlagEquiv (c : HasCyclicStep X F m a u v L) (n : ℤ) :
    {C // HasCyclicFlag q X F m a u v t d L C} ≃
      {C // IsScalarFlag (A.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
        (U ^ (n + 1) • L) (U ^ n • L) C} :=
  (HasCyclicFlag.shiftEquiv q X F m a u v t d L n).trans
    (Equiv.subtypeEquivRight fun C ↦ by
      have cs := c.shift (smulOfUnit_commute q X) (smulOfUnit_commute q F) A.F_mul_X
        (smulOfUnit_smul q _) n
      have h := A.hasCyclicFlag_zero_iff (fun i ↦ (↑(q ^ n) : R) * t i) d cs C
      rw [← mul_smul, ← zpow_one_add, add_comm 1 n] at h
      exact h)

@[simp] theorem zeroScalarFlagEquiv_apply (n : ℤ)
    (C : {C // HasCyclicFlag q X F m a u v t d L C}) (j) :
    (A.zeroScalarFlagEquiv t d c n C).val j = U ^ n • C.val j := by
  simp [zeroScalarFlagEquiv]

@[simp] theorem zeroScalarFlagEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (A.lift (Z q (-a, m))) (fun i ↦ (↑(q ^ n) : R) * t i) d
      (U ^ (n + 1) • L) (U ^ n • L) C}) (j) :
    ((A.zeroScalarFlagEquiv t d c n).symm C).val j = U ^ (-n) • C.val j := by
  simp [zeroScalarFlagEquiv]

end Zero

section Infinity

variable (t : Fin r → Rˣ) (d : Fin r → ℕ)

variable (c : HasCyclicStep (toLinearEquiv A.X)⁻¹ (toLinearEquiv A.F) m a u v L)

include c in
/-- In the infinity chart, the ambient character has values
`q ^ (-m) * t i` on the unshifted flag with reciprocal end labels. -/
theorem hasCyclicFlag_infty_iff (C : Fin (r + 1) → Submodule R M) :
    HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C ↔
      IsScalarFlag (A.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ ↑(q ^ (-(m : ℤ)) * t i)) d
        (V • L) L C := by
  let G := (X⁻¹) ^ (-a) * F ^ (m : ℤ)
  have hp := (A.characterAction_neg_neg_smul_eq_iff a m L).mpr c.turn
  rw [← characterAction_toLinearMap,
    ← isScalarFlag_inv_units_iff (t := fun i ↦ q ^ (-(m : ℤ)) * t i) hp,
    inv_characterAction_neg_neg]
  have he : (smulOfUnit (q ^ (κ + m)) * G).toLinearMap =
      (↑(q ^ (κ + m)) : R) • G.toLinearMap := rfl
  rw [he, ← isScalarFlag_smul_iff (q ^ (-(κ + m))), smul_smul, ← Units.val_mul, ← zpow_add,
    neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  have heq (i : Fin r) : q ^ (-(κ + m)) * (q ^ (-(m : ℤ)) * t i)⁻¹ =
      q⁻¹ ^ κ * (t i)⁻¹ := by
    rw [mul_inv, ← mul_assoc, ← zpow_neg, neg_neg, ← zpow_add, inv_zpow,
      show -(κ + m) + m = -κ by omega, zpow_neg]
  simp only [← Units.val_mul, heq]
  exact ⟨fun h ↦ h.flag, fun h ↦ ⟨A.F_mul_inv_X, c, h⟩⟩

/-- The extra local period at infinity is exactly the twist by the local
variable. At ambient degree `n` the graded values are again `q ^ n * t i`. -/
def inftyScalarFlagEquiv (c : HasCyclicStep X⁻¹ F m a u v L) (n : ℤ) :
    {C // HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C} ≃
      {C // IsScalarFlag (A.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ ↑(q ^ n * t i)) d
        (V ^ (n + m + 1) • L) (V ^ (n + m) • L) C} :=
  (HasCyclicFlag.shiftEquiv q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L (n + m)).trans
    (Equiv.subtypeEquivRight fun C ↦ by
      have cs := c.shift (smulOfUnit_commute q⁻¹ X⁻¹) (smulOfUnit_commute q⁻¹ F)
        A.F_mul_inv_X (smulOfUnit_smul q⁻¹ _) (n + m)
      have h := A.hasCyclicFlag_infty_iff (fun i ↦ q ^ (n + m) * t i) d cs C
      rw [← mul_smul, ← zpow_one_add, add_comm 1] at h
      simp only [← mul_assoc, ← zpow_add, show -(m : ℤ) + (n + m) = n by omega,
        mul_inv, inv_zpow, Units.val_mul] at h ⊢
      exact h)

@[simp] theorem inftyScalarFlagEquiv_apply (n : ℤ)
    (C : {C // HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C}) (j) :
    (A.inftyScalarFlagEquiv t d c n C).val j = V ^ (n + m) • C.val j := by
  simp [inftyScalarFlagEquiv]

@[simp] theorem inftyScalarFlagEquiv_symm_apply (n : ℤ)
    (C : {C // IsScalarFlag (A.lift (Z q (-a, -(m : ℤ)))) (fun i ↦ ↑(q ^ n * t i)) d
      (V ^ (n + m + 1) • L) (V ^ (n + m) • L) C}) (j) :
    ((A.inftyScalarFlagEquiv t d c n).symm C).val j = V ^ (-(n + m)) • C.val j := by
  simp [inftyScalarFlagEquiv]

/-- At ambient degree zero the entire refinement at infinity is multiplied
by the inverse ambient coordinate, including both endpoints. -/
theorem inftyScalarFlagEquiv_zero_apply
    (C : {C // HasCyclicFlag q⁻¹ X⁻¹ F m a u v (fun i ↦ ↑(t i)⁻¹) d L C}) (j) :
    (A.inftyScalarFlagEquiv t d c 0 C).val j = X⁻¹ • C.val j := by
  simpa only [inftyScalarFlagEquiv_apply, zero_add, zpow_one, zpow_zero, mul_one, mul_zero,
    add_zero] using (C.property.translate_eq 1 0 j).symm

end Infinity

end IntegralTorus.Operators

end QPainleve
