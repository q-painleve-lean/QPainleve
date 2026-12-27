/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Character
public import QPainleve.RingTheory.LaurentSeries.Cyclic.Filtration
import all QPainleve.RingTheory.LaurentSeries.EndpointBlock.Basic

/-!
# Endpoint coefficients and their transport

Read the coefficient of degree s in the residue basis. Vanishing below a
threshold defines the filtration even for a nonreduced coefficient ring.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries QPainleve.LaurentSeries
open LinearMap (vanishingStep)
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

section Monomial

variable {R : Type*} [Semiring R] {m : ℕ} (τ : Rˣ) (n : ℤ)

@[simp] theorem degreeCoeff_monomial (m : ℕ) (s : ℤ) :
    degreeCoeff R m s (monomial m τ n s) = (↑(τ ^ (n * (s / m))) : R) := by
  simp [monomial_def]

/-- A signed monomial has no coefficient away from its own degree. -/
@[simp] theorem degreeCoeff_monomial_of_ne (τ : Rˣ) (n : ℤ) {s k : ℤ} (h : k ≠ s) :
    degreeCoeff R m k (monomial m τ n s) = 0 := by
  simp [monomial_def, h]

end Monomial

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m] (p τ : Rˣ) (a ℓ n : ℤ)
local notation "V" => (ZMod m → R⸨X⸩)

theorem degreeCoeff_frobenius (s : ℤ) (x : V) :
    degreeCoeff R m (s + a) (frobenius m p τ a ℓ n x) =
      (↑(weight τ a ℓ n (s : ZMod m) * p ^ (s / m)) : R) * degreeCoeff R m s x := by
  rw [frobenius_eq_mulVec, degreeCoeff_cyclicMonomialMatrix_mulVec]

/-- On arbitrary Laurent series a full turn followed by removal of the local
coordinate power is diagonal on every coefficient. -/
theorem degreeCoeff_full_turn (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) (x : V) :
    degreeCoeff R m s ((unitX ^ (-a) : R⸨X⸩ˣ) • (frobenius m p τ a ℓ n)^[m] x) =
      (↑(p ^ (s + (a - 1) * (m - 1 : ℤ) / 2)) * (τ : R)) * degreeCoeff R m s x := by
  rw [degreeCoeff_apply, iterate_frobenius_apply p τ a ℓ n h, coeff_smul, coeff_rescale,
    degreeCoeff_apply, smul_eq_mul, ← mul_assoc, mul_right_comm _ (τ : R), ← Units.val_mul,
    ← zpow_natCast, ← zpow_mul, ← zpow_add, add_right_comm, ZMod.val_intCast,
    Int.emod_add_mul_ediv]

open IntegralTorus

variable (q t : Rˣ) {a ℓ n : ℤ}

private theorem degreeCoeff_positive_turn {p τ : Rˣ} {r i : ℤ} (hq : p ^ r = q)
    (hi : r * i = -a) (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) (x : V)
    {c : R} (he : action m τ a ℓ n q hq (Z q (i, m)) (monomial m τ n s) =
      c • monomial m τ n s) :
    degreeCoeff R m s (action m τ a ℓ n q hq (Z q (i, m)) x) = c * degreeCoeff R m s x := by
  have hh := congrArg (degreeCoeff R m s) he
  rw [action_Z_natCast, hi, map_smul, degreeCoeff_full_turn p τ a ℓ n h, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, degreeCoeff_monomial] at hh
  rw [action_Z_natCast, hi, map_smul, degreeCoeff_full_turn p τ a ℓ n h, smul_eq_mul,
    ← mul_assoc, (τ ^ (n * (s / m))).isUnit.mul_left_inj.mp hh]

/-- At zero the coefficient at degree s intertwines the boundary character
and the scalar q^s t on the entire punctured lattice. -/
theorem degreeCoeff_action_Z_zero (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) (x : V) :
    degreeCoeff R m s (action m t a ℓ n q (zpow_one q) (Z q (-a, m)) x) =
      (↑(q ^ s * t) : R) * degreeCoeff R m s x :=
  degreeCoeff_positive_turn q (zpow_one q) (one_mul _) h s x (action_Z_zero_monomial q t h s)

/-- At infinity the reversed character has degree shift −m on every
coefficient, including the negative Laurent tail. -/
theorem degreeCoeff_action_Z_infty (h : (m : ℤ) * ℓ + a * n = 1) (s : ℤ) (x : V) :
    degreeCoeff R m s (action m t⁻¹ a ℓ n q (show (q⁻¹) ^ (-1 : ℤ) = q by simp)
      (Z q (-a, -(m : ℤ))) x) = (↑(q ^ (s - m) * t) : R) * degreeCoeff R m s x := by
  let ρ := action m t⁻¹ a ℓ n q (show (q⁻¹) ^ (-1 : ℤ) = q by simp)
  let v : ℤ × ℤ := (-a, -(m : ℤ))
  let c := q ^ (s - m) * t
  have he : ρ (Z q v) (monomial m t⁻¹ n s) = (c : R) • monomial m t⁻¹ n s :=
    action_Z_infty_monomial q t h s
  have hn := apply_Z_neg_of_eigen ρ he
  rw [show -v = (a, (m : ℤ)) by simp [v]] at hn
  have hh := degreeCoeff_positive_turn q (show (q⁻¹) ^ (-1 : ℤ) = q by simp)
    (neg_one_mul a) h s (ρ (Z q v) x) hn
  change degreeCoeff R m s (ρ (Z q v) x) = (c : R) * degreeCoeff R m s x
  rw [← show -v = (a, (m : ℤ)) by simp [v]] at hh
  change degreeCoeff R m s (ρ (Z q (-v)) (ρ (Z q v) x)) = _ at hh
  rw [← mul_apply_eq_comp, ← map_mul, Z_mul, neg_add_cancel, Z_zero, map_smul, map_one,
    LinearMap.smul_apply, one_apply_eq_self, map_smul, smul_eq_mul,
    show IntegralTorus.twist (-v) v = -ε v by simpa using twist_neg (-v)] at hh
  apply (q ^ (-ε v) * c⁻¹).isUnit.mul_right_inj.mp
  rw [← hh, ← mul_assoc, ← Units.val_mul, inv_mul_cancel_right]

/-- Frobenius translates the full filtration by a. -/
theorem frobenius_mem_step_iff (a ℓ n s : ℤ) (x : V) :
    frobenius m p τ a ℓ n x ∈ vanishingStep (degreeCoeff R m) (s + a) ↔
      x ∈ vanishingStep (degreeCoeff R m) s := by
  rw [vanishingStep_degreeCoeff_eq_weightedLattice, vanishingStep_degreeCoeff_eq_weightedLattice,
    Int.cast_add, add_div]
  let w := fun i : ZMod m ↦ (i.val : ℚ) / m
  have h : Set.BijOn (frobenius m p τ a ℓ n) (weightedLattice R R w ((s : ℚ) / m))
      (weightedLattice R R w ((s : ℚ) / m + (a : ℚ) / m)) := by
    unfold frobenius
    apply Equiv.bijOn_monomialRescaleEquiv
    exact ZMod.ediv_add_val_div a
  rw [← SetLike.mem_coe, ← h.image_eq]
  exact (frobenius m p τ a ℓ n).injective.mem_set_image

end QPainleve.EndpointBlock
