/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic
public import QPainleve.Algebra.QuantumTorus.IntegralTwist
import TauCeti.RingTheory.HahnSeries.Addition

/-!
# Integral quantum torus characters on endpoint monomials

At zero the coordinate is z, at infinity it is its inverse. The boundary
character at infinity is the negative of the character computed by a positive
full turn. Its normalization contributes an extra inverse power of q.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommSemiring R] (m : ℕ) (p τ : Rˣ) (a ℓ n r : ℤ)

local notation "V" => (ZMod m → R⸨X⸩)

/-- Use the r-th power of the local coordinate and the endpoint Frobenius
as a quantum torus pair with multiplier p^r. -/
def operators : IntegralTorus.Operators (p ^ r) (Module.End R V) where
  X := Units.map (Algebra.lsmul R (A := R⸨X⸩) R V).toMonoidHom (unitX ^ r)
  F := LinearMap.GeneralLinearGroup.ofLinearEquiv (frobenius m p τ a ℓ n)
  relation := by
    apply Units.ext
    apply LinearMap.ext
    intro x
    change frobenius m p τ a ℓ n ((↑(unitX ^ r : R⸨X⸩ˣ) : R⸨X⸩) • x) =
      (↑(p ^ r) : R) • (↑(unitX ^ r : R⸨X⸩ˣ) : R⸨X⸩) • frobenius m p τ a ℓ n x
    rw [frobenius_smul, val_unitX_zpow, rescale_single, ← smul_eq_mul,
      TauCeti.hahnSeries_single_smul, smul_assoc]

/-- A signed coordinate power acts as multiplication by the corresponding
Laurent monomial. -/
@[simp] theorem operators_X_zpow (k : ℤ) (x : V) :
    (↑((operators m p τ a ℓ n r).X ^ k) : Module.End R V) x =
      (unitX ^ (r * k) : R⸨X⸩ˣ) • x := by
  simp only [operators, ← map_zpow, ← zpow_mul]
  rfl

/-- The first generator multiplies by the chosen coordinate power. -/
@[simp] theorem operators_X_apply (x : V) :
    (↑(operators m p τ a ℓ n r).X : Module.End R V) x = (unitX ^ r : R⸨X⸩ˣ) • x := by
  simpa only [zpow_one, mul_one] using operators_X_zpow m p τ a ℓ n r 1 x

/-- Signed powers of the second generator act by integer powers of the
Frobenius automorphism. -/
@[simp] theorem operators_F_zpow (k : ℤ) (x : V) :
    (↑((operators m p τ a ℓ n r).F ^ k) : Module.End R V) x =
      (frobenius m p τ a ℓ n ^ k) x := by
  change (LinearMap.GeneralLinearGroup.generalLinearEquiv R V
    ((operators m p τ a ℓ n r).F ^ k)) x = _
  rw [map_zpow]
  rfl

/-- The second generator applies the endpoint Frobenius. -/
@[simp] theorem operators_F_apply (x : V) :
    (↑(operators m p τ a ℓ n r).F : Module.End R V) x = frobenius m p τ a ℓ n x := by
  simpa only [zpow_one] using operators_F_zpow m p τ a ℓ n r 1 x

variable {p r} (q : Rˣ)

/-- The endpoint action in an ambient torus with specified parameter q. -/
def action (h : p ^ r = q) : IntegralTorus.Torus q →ₐ[R] Module.End R V :=
  h ▸ (operators m p τ a ℓ n r).lift

@[simp] theorem action_Z (h : p ^ r = q) (i : ℤ) (j : ℤ) (x : V) :
    action m τ a ℓ n q h (IntegralTorus.Z q (i, j)) x =
      (↑(q ^ IntegralTorus.weight (i, j)) : R) •
        (unitX ^ (r * i) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n ^ j) x := by
  subst q
  rw [action, IntegralTorus.Operators.lift_Z, Units.val_mul, LinearMap.smul_apply,
    mul_apply_eq_comp, operators_X_zpow, operators_F_zpow]

theorem action_Z_natCast (h : p ^ r = q) (i : ℤ) (j : ℕ) (x : V) :
    action m τ a ℓ n q h (IntegralTorus.Z q (i, j)) x =
      (↑(q ^ IntegralTorus.weight (i, j)) : R) •
        (unitX ^ (r * i) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[j] x := by
  rw [action_Z, zpow_natCast, pow_apply_eq_iterate]

end QPainleve.EndpointBlock

namespace QPainleve.EndpointBlock

open IntegralTorus

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] (q t : Rˣ) {a ℓ n : ℤ}

/-- The boundary character at zero acts on the monomial of degree s
by the label times q^s. -/
theorem action_Z_zero_monomial (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) :
    action m t a ℓ n q (zpow_one q) (Z q (-a, m)) (monomial m t n s) =
      (↑(q ^ s * t) : R) • monomial m t n s := by
  have hc : IsCoprime a (m : ℤ) := ⟨n, ℓ, by linear_combination h⟩
  rw [action_Z_natCast, one_mul, iterate_frobenius_monomial q t a ℓ n h,
    weight_neg_fst_of_isCoprime hc, ← mul_smul, ← mul_assoc, ← Units.val_mul, ← zpow_add,
    Units.val_mul]
  ring_nf

/-- At infinity the ambient degree of the monomial is s − m. -/
theorem action_Z_infty_monomial (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) :
    action m t⁻¹ a ℓ n q (show (q⁻¹) ^ (-1 : ℤ) = q by simp)
      (Z q (-a, -(m : ℤ))) (monomial m t⁻¹ n s) =
      (↑(q ^ (s - m) * t) : R) • monomial m t⁻¹ n s := by
  have hc : IsCoprime a (m : ℤ) := ⟨n, ℓ, by linear_combination h⟩
  let ρ := action m t⁻¹ a ℓ n q (show (q⁻¹) ^ (-1 : ℤ) = q by simp)
  have he : ρ (Z q (a, m)) (monomial m t⁻¹ n s) =
      (↑(q ^ ((m : ℤ) - 1 - s) * t⁻¹) : R) • monomial m t⁻¹ n s := by
    unfold ρ
    rw [action_Z_natCast, neg_one_mul, iterate_frobenius_monomial q⁻¹ t⁻¹ a ℓ n h,
      weight_of_isCoprime hc, ← mul_smul, ← mul_assoc, ← Units.val_mul, inv_zpow, ← zpow_neg,
      ← zpow_add, Units.val_mul]
    ring_nf
  have hh := apply_Z_neg_of_eigen ρ he
  rw [ε_of_isCoprime hc, mul_inv, inv_inv, ← mul_assoc, ← zpow_neg, ← zpow_add] at hh
  rw [show -(1 : ℤ) + -((m : ℤ) - 1 - s) = s - m by omega] at hh
  exact hh

end QPainleve.EndpointBlock
