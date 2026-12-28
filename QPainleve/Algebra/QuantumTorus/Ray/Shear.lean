/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Ray.Operators

/-! # Exact shear law for the degree-one operator -/

public noncomputable section

open Module Module.Basis Multiplicative TauCeti TwistedMonoidAlgebra

namespace QPainleve.IntegralTorus

variable {N : Type*} [AddCommGroup N] [Free ℤ N] (o : Orientation ℤ N (Fin 2))
    (h : finrank ℤ N = 2) {R : Type*} [CommSemiring R] (q : Rˣ)
    {A : Type*} [Semiring A] [Algebra R A] {v : N} {m : Dual ℤ N} (hm : m v = 1)

local notation "β" => o.intersectionForm v

variable (a : OrientedTorus o h q →ₐ[R] A) {m' : Dual ℤ N} (hm' : m' v = 1)

local notation "P" => rayOperatorEquiv o h q hm a
local notation "Q" => rayOperatorEquiv o h q hm' a

/-- The boundary operator is independent of the degree-one character. -/
theorem rayOperatorEquiv_F_eq : (Q).F = (P).F := by
  apply Units.ext
  rw [rayOperatorEquiv_F, rayOperatorEquiv_F]

/-- In ordered coordinates the shear includes the q-power coming from
the product of the boundary monomial with a degree-one monomial. -/
theorem rayOperatorEquiv_X_eq_ordered (k : ℤ) (hk : m' = m + k • β) :
    (Q).X = Units.map (algebraMap R A) (q ^ k) * (P).X * (P).F ^ k := by
  have he : m' (o.transverse h m) = k := by simp [hk, hm]
  have hw : weight (1, k) = k - 1 := by
    rw [weight_of_isCoprime isCoprime_one_left]
    simp
  have hq : q * q ^ (k - 1) = q ^ k := by
    simpa only [zpow_one, show 1 + (k - 1) = k by omega] using (zpow_add q 1 (k - 1)).symm
  apply Units.ext
  rw [rayOperatorEquiv_X, apply_of_eq_ordered o h q hm a m', hm', he, hw, zpow_one,
    ← mul_smul, ← Units.val_mul, hq]
  simp [Algebra.smul_def, mul_assoc, -map_zpow]

/-- With the boundary factor on the left the shear has no scalar correction. -/
theorem rayOperatorEquiv_X_eq (k : ℤ) (hk : m' = m + k • β) :
    (Q).X = (P).F ^ k * (P).X := by
  rw [rayOperatorEquiv_X_eq_ordered o h q hm a hm' k hk]
  simpa only [zpow_one, mul_one] using ((P).zpow_comm k 1).symm

/-- Changing the degree-one character in the raw monomial convention. -/
theorem of_eq_ordered_of_boundary_shift (k : ℤ) (hk : m' = m + k • β) :
    a (of (ofAdd m')) = ((q ^ k : Rˣ) : R) •
      (a (of (ofAdd m)) * ((P).F ^ k : Aˣ).val) := by
  have he := congrArg Units.val (rayOperatorEquiv_X_eq_ordered o h q hm a (by simp [hk, hm]) k hk)
  rw [Units.val_mul, Units.val_mul, rayOperatorEquiv_X, rayOperatorEquiv_X, Units.coe_map,
    MonoidHom.coe_ofClass, ← Algebra.smul_def, smul_comm, smul_mul_assoc, smul_mul_assoc] at he
  have hi := congrArg (fun x : A ↦ (↑q⁻¹ : R) • x) he
  simpa only [smul_smul, ← mul_assoc, Units.inv_mul, one_mul, one_smul] using hi

end QPainleve.IntegralTorus
