/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cyclic.Flag.Basic
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Surjectivity
import QPainleve.LinearAlgebra.Submodule.ScalarFlag.Transport

/-! # Refinement of every degree of a cyclic filtration -/

public section

open scoped Pointwise
open MonomialFiber LinearEquiv Submodule

namespace QPainleve.ToricQConnection

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {r : ℕ}

namespace HasCyclicFlag

variable {p : Rˣ} {z F : M ≃ₗ[R] M} {m : ℕ} {a u v : ℤ}
    {t : Fin r → R} {d : Fin r → ℕ} {L : Submodule R M} {C : Fin (r + 1) → Submodule R M}
    (h : HasCyclicFlag p z F m a u v t d L C)

local notation "G" => z ^ (-a) * F ^ (m : ℤ)
local notation "T" => z ^ u * F ^ v
local notation "κ" => (a - 1) * ((m : ℤ) - 1) / 2

include h

/-- Every Laurent monomial transports the flag to the interval of its
degree. The turn on successive quotients picks up p to that degree. -/
theorem translate (i j : ℤ) :
    IsScalarFlag (G).toLinearMap
      (fun l ↦ (↑(p ^ ((m : ℤ) * i + a * j + κ)) : R) * t l) d
      ((T) ^ ((m : ℤ) * i + a * j + 1) • L) ((T) ^ ((m : ℤ) * i + a * j) • L)
      (fun l ↦ (z ^ i * F ^ j) • C l) := by
  have hz := smulOfUnit_commute p z
  have hf := smulOfUnit_commute p F
  have hp := smulOfUnit_smul p L
  have e := hz.ordered_comm hf h.relation (-a) (m : ℤ) i j
  rw [mul_neg, sub_neg_eq_add, mul_comm j a, smulOfUnit_zpow] at e
  have H := h.flag.map (z ^ i * F ^ j) (T' := (G).toLinearMap)
    (u := (↑(p ^ ((m : ℤ) * i + a * j)) : R)) (fun x ↦ DFunLike.congr_fun e x)
  have he := ordered_smul_parameter hz hf h.relation hp h.cyclic.bezout h.cyclic.turn i j 1
  rw [zpow_one, add_comm] at he
  rw [← he, ← ordered_smul hz hf h.relation hp h.cyclic.bezout h.cyclic.turn i j]
  simpa only [zpow_add _ (_ + _) κ, Units.val_mul, mul_assoc] using! H

/-- The turn fixes all intermediate lattices, even without imposing
unit hypotheses on the boundary values. -/
theorem turn (l : Fin (r + 1)) : (G) • C l = C l :=
  h.flag.map_eq_self_of_map_last h.cyclic.turn l

/-- The translates of each flag step are determined by the degree alone. -/
theorem translate_eq (i j : ℤ) (l : Fin (r + 1)) :
    (z ^ i * F ^ j) • C l = (T) ^ ((m : ℤ) * i + a * j) • C l :=
  ordered_smul (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _) h.cyclic.bezout (h.turn l) i j

/-- Independence of every translated flag step from the Bézout solution. -/
theorem parameter_eq {u' v' : ℤ} (hb : (m : ℤ) * u' + a * v' = 1)
    (k : ℤ) (l : Fin (r + 1)) :
    (z ^ u' * F ^ v') ^ k • C l = (T) ^ k • C l :=
  parameter_zpow_smul_eq (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _) h.cyclic.bezout (h.turn l) hb k

/-- Translating the lattice by an arbitrary integer translates the
whole flag and multiplies each boundary value by the same power of p. -/
theorem shift (n : ℤ) :
    HasCyclicFlag p z F m a u v (fun i ↦ (↑(p ^ n) : R) * t i) d
      ((T) ^ n • L) (fun l ↦ (T) ^ n • C l) := by
  refine ⟨h.relation, h.cyclic.shift (smulOfUnit_commute p z) (smulOfUnit_commute p F)
    h.relation (smulOfUnit_smul p _) n, ?_⟩
  have e : (m : ℤ) * (u * n) + a * (v * n) = n := by
    rw [← mul_assoc, ← mul_assoc, ← add_mul, h.cyclic.bezout, one_mul]
  have H := h.translate (u * n) (v * n)
  simp only [h.translate_eq, e, add_comm n κ, zpow_add _ κ, Units.val_mul, mul_assoc] at H
  rw [← mul_smul, ← zpow_one_add, add_comm 1 n]
  exact H

omit h

variable (t d)

/-- Transport the entire flag by an arbitrary power of the cyclic
parameter. The inverse translates back by the opposite power. -/
noncomputable def shiftEquiv (q : Rˣ) (z F : M ≃ₗ[R] M) (m : ℕ) (a u v : ℤ)
    (t : Fin r → R) (d : Fin r → ℕ) (L : Submodule R M) (k : ℤ) :
    {C // HasCyclicFlag q z F m a u v t d L C} ≃
      {C // HasCyclicFlag q z F m a u v (fun i ↦ (↑(q ^ k) : R) * t i) d
        ((z ^ u * F ^ v) ^ k • L) C} where
  toFun C := ⟨_, C.property.shift k⟩
  invFun C := ⟨fun j ↦ (z ^ u * F ^ v) ^ (-k) • C.val j, by
    simpa only [zpow_neg, inv_smul_smul, ← mul_assoc, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_mul] using C.property.shift (-k)⟩
  left_inv C := by
    apply Subtype.ext
    funext j
    exact show (z ^ u * F ^ v) ^ (-k) • (z ^ u * F ^ v) ^ k • C.val j = C.val j by
      rw [zpow_neg, inv_smul_smul]
  right_inv C := by
    apply Subtype.ext
    funext j
    exact show (z ^ u * F ^ v) ^ k • (z ^ u * F ^ v) ^ (-k) • C.val j = C.val j by
      rw [zpow_neg, smul_inv_smul]

@[simp] theorem shiftEquiv_apply (k : ℤ)
    (C : {C // HasCyclicFlag q z F m a u v t d L C}) (j) :
    (shiftEquiv q z F m a u v t d L k C).val j = (T) ^ k • C.val j := by rfl

@[simp] theorem shiftEquiv_symm_apply (k : ℤ)
    (C : {C // HasCyclicFlag q z F m a u v (fun i ↦ (↑(q ^ k) : R) * t i) d
      ((T) ^ k • L) C}) (j) :
    ((shiftEquiv q z F m a u v t d L k).symm C).val j = (T) ^ (-k) • C.val j := by rfl

end HasCyclicFlag

end QPainleve.ToricQConnection
