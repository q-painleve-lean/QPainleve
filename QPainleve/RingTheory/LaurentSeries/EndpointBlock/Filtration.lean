/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.RingTheory.LaurentSeries.EndpointBlock.Character
import QPainleve.Data.ZMod.IntCast

/-!
# Endpoint coefficients and their transport

Read the coefficient of degree s in the residue basis. Vanishing below a
threshold defines the filtration even for a nonreduced coefficient ring.
-/

public noncomputable section

open HahnSeries TauCeti.LaurentSeries
open scoped LaurentSeries

namespace QPainleve.EndpointBlock

variable {R : Type*} [CommSemiring R] {m : ℕ} [NeZero m]
local notation "V" => (ZMod m → R⸨X⸩)

omit [NeZero m] in
/-- Coefficient at degree s in the residue basis, before normalizing by τ. -/
def degreeCoeff (R : Type*) [CommSemiring R] (m : ℕ) (s : ℤ) :
    (ZMod m → R⸨X⸩) →ₗ[R] R :=
  (HahnSeries.coeff.linearMap (s / (m : ℤ))).comp (LinearMap.proj (s : ZMod m))

omit [NeZero m] in
theorem degreeCoeff_apply (s : ℤ) (x : V) :
    degreeCoeff R m s x = (x (s : ZMod m)).coeff (s / m) := by rfl

variable (p τ : Rˣ) (a ℓ n : ℤ)

omit [NeZero m] in
@[simp] theorem degreeCoeff_monomial (m : ℕ) (s : ℤ) :
    degreeCoeff R m s (monomial m τ n s) = (↑(τ ^ (n * (s / m))) : R) := by
  simp [degreeCoeff_apply, monomial_def]

/-- A signed monomial has no coefficient away from its own degree. -/
theorem degreeCoeff_monomial_of_ne (τ : Rˣ) (n : ℤ) {s k : ℤ} (h : k ≠ s) :
    degreeCoeff R m k (monomial m τ n s) = 0 := by
  rw [degreeCoeff_apply, monomial_def]
  by_cases he : (k : ZMod m) = s
  · have hd : k / (m : ℤ) ≠ s / m := by
      intro hd
      have hh := congrArg (fun i : ZMod m ↦ (i.val : ℤ)) he
      simp only [ZMod.val_intCast] at hh
      apply h
      calc
        k = k % m + m * (k / m) := (Int.emod_add_mul_ediv _ _).symm
        _ = s := by rw [hh, hd, Int.emod_add_mul_ediv]
    simp [he, hd]
  · simp [Pi.single_eq_of_ne he]

theorem degreeCoeff_unitX (s k : ℤ) (x : V) :
    degreeCoeff R m (s + m * k) ((unitX ^ k : R⸨X⸩ˣ) • x) = degreeCoeff R m s x := by
  simp [degreeCoeff_apply, Units.smul_def, val_unitX_zpow, coeff_single_mul,
    Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m))]

theorem degreeCoeff_frobenius (s : ℤ) (x : V) :
    degreeCoeff R m (s + a) (frobenius m p τ a ℓ n x) =
      (↑(weight τ a ℓ n (s : ZMod m) * p ^ (s / m)) : R) * degreeCoeff R m s x := by
  have hd : (s + a) / (m : ℤ) = (a + (s : ZMod m).val) / m + s / m := by
    simpa using (ZMod.ediv_add_val_add_ediv a s (0 : ZMod m)).symm
  rw [degreeCoeff_apply, Int.cast_add, frobenius_apply_add, coeff_single_mul,
    hd, add_sub_cancel_left, coeff_rescale, Units.val_mul, mul_assoc, degreeCoeff_apply]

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
  rw [action_Z, hi, map_smul, degreeCoeff_full_turn p τ a ℓ n h, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, degreeCoeff_monomial] at hh
  rw [action_Z, hi, map_smul, degreeCoeff_full_turn p τ a ℓ n h, smul_eq_mul,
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

omit [NeZero m] in
/-- The submodule where all residue coefficients below the given bound vanish. -/
def step (R : Type*) [CommSemiring R] (m : ℕ) (s : ℤ) :
    Submodule R (ZMod m → R⸨X⸩) :=
  ⨅ k < s, LinearMap.ker (degreeCoeff R m k)

omit [NeZero m] in
theorem mem_step_iff {s : ℤ} {x : V} :
    x ∈ step R m s ↔ ∀ k < s, degreeCoeff R m k x = 0 := by
  simp only [step, Submodule.mem_iInf, LinearMap.mem_ker]

omit [NeZero m] in
theorem step_antitone : Antitone (step R m) :=
  fun _ _ h _ hx ↦ mem_step_iff.mpr fun k hk ↦ mem_step_iff.mp hx k (hk.trans_le h)

/-- The signed coordinate power translates the full filtration. -/
theorem unitX_smul_mem_step_iff (s k : ℤ) (x : V) :
    (unitX ^ k : R⸨X⸩ˣ) • x ∈ step R m (s + m * k) ↔ x ∈ step R m s := by
  rw [mem_step_iff, mem_step_iff, ← (Equiv.addRight ((m : ℤ) * k)).forall_congr_right]
  simp only [Equiv.coe_addRight, add_lt_add_iff_right, degreeCoeff_unitX]

/-- Frobenius translates the full filtration by a. -/
theorem frobenius_mem_step_iff (a ℓ n s : ℤ) (x : V) :
    frobenius m p τ a ℓ n x ∈ step R m (s + a) ↔ x ∈ step R m s := by
  rw [mem_step_iff, mem_step_iff, ← (Equiv.addRight a).forall_congr_right]
  simp only [Equiv.coe_addRight, add_lt_add_iff_right, degreeCoeff_frobenius,
    Units.mul_right_eq_zero]

/-- Recover any coefficient by combining its residue and Laurent exponent. -/
@[simp↓] theorem degreeCoeff_val_add_mul (i : ZMod m) (k : ℤ) (x : ZMod m → R⸨X⸩) :
    degreeCoeff R m (i.val + m * k) x = (x i).coeff k := by
  rw [degreeCoeff_apply, Int.add_mul_ediv_left _ _ (Int.natCast_ne_zero.mpr (NeZero.ne m)),
    Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr i.val_lt)]
  simp

/-- The residue filtration is separated, even with nilpotents in the base. -/
theorem iInf_step_eq_bot (R : Type*) [CommSemiring R] (m : ℕ) [NeZero m] :
    ⨅ s, step R m s = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  change x = 0
  funext i
  ext k
  rw [Pi.zero_apply, coeff_zero, ← degreeCoeff_val_add_mul]
  exact mem_step_iff.mp ((Submodule.mem_iInf _).mp hx _) _ (lt_add_one _)

variable {A : Module.End R (ZMod m → R⸨X⸩)} {c : ℤ → R}

omit [NeZero m] in
/-- A coefficientwise scalar action preserves every lower bound. -/
theorem step_le_comap_of_diagonal
    (ha : ∀ i x, degreeCoeff R m i (A x) = c i * degreeCoeff R m i x) (s : ℤ) :
    step R m s ≤ (step R m s).comap A := by
  intro x hx
  exact mem_step_iff.mpr fun i hi ↦ by rw [ha, mem_step_iff.mp hx i hi, mul_zero]

end QPainleve.EndpointBlock
