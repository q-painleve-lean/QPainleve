/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.IntegralTwist
public import QPainleve.LinearAlgebra.GeneralLinearGroup
public import QPainleve.Algebra.Module.Submodule.Pointwise

/-! # The action of an integral torus operator pair on vectors and submodules -/

public section

open scoped Pointwise

namespace QPainleve.IntegralTorus

variable {R A M : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    {q : Rˣ} (p : Operators q A)

/-- The two operators commute on the lattice of submodules, including for
negative powers. -/
theorem Operators.zpow_smul_comm (i j : ℤ) (L : Submodule R M) :
    p.F ^ i • p.X ^ j • L = p.X ^ j • p.F ^ i • L := by
  rw [← mul_smul, p.zpow_comm, mul_smul, mul_smul, Submodule.units_map_algebraMap_smul]

/-- The coordinate preserves the common submodule of two consecutive translates. -/
theorem Operators.X_smul_inf_F_smul {H : Submodule R M} (hX : p.X • H = H) :
    p.X • (H ⊓ p.F • H) = H ⊓ p.F • H := by
  have he : p.F • p.X • H = p.X • p.F • H := by
    simpa only [zpow_one] using p.zpow_smul_comm 1 1 H
  have hi : p.X • (H ⊓ p.F • H) = p.X • H ⊓ p.X • p.F • H :=
    Submodule.map_inf (DistribSMul.toLinearMap R M p.X) (MulAction.injective p.X)
  rw [hi, ← he, hX]

namespace Operators

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    {q : Rˣ} (p : Operators q (Module.End R M))

/-- Moving X to the left of the j-th translate of a vector. -/
theorem F_zpow_X (j : ℤ) (x : M) :
    p.F ^ j • p.X • x = (↑(q ^ j) : R) • p.X • p.F ^ j • x := by
  have h := p.zpow_comm j 1
  rw [zpow_one, mul_one] at h
  rw [← mul_smul, h, mul_smul, mul_smul]
  rfl

/-- Moving X to the right of the j-th translate of a vector. -/
theorem X_F_zpow (j : ℤ) (x : M) :
    p.X • p.F ^ j • x = (↑(q ^ (-j)) : R) • p.F ^ j • p.X • x := by
  rw [F_zpow_X, ← mul_smul (↑(q ^ (-j)) : R), ← Units.val_mul, zpow_neg,
    inv_mul_cancel, Units.val_one, one_smul]

/-- Each translate is an eigenvector at the corresponding weight. -/
theorem X_translate {p : Operators q (Module.End R M)} {a : Rˣ} {v : M}
    (hv : p.X • v = (a : R) • v) (j : ℤ) :
    p.X • p.F ^ j • v = (↑(q ^ (-j) * a) : R) • p.F ^ j • v := by
  rw [p.X_F_zpow, hv, Units.smul_def (p.F ^ j), Module.End.smul_def, map_smul,
    Units.val_mul, mul_smul]
  rfl

/-- Torus invariance can be checked on the two families of pure powers.
The integral normalization uses only units, so this also works over rings. -/
theorem mapsTo_lift_iff (P : Submodule R M) :
    (∀ a, Set.MapsTo (p.lift a) P P) ↔
      (∀ i : ℤ, Set.MapsTo (p.X ^ i).val P P) ∧
      (∀ j : ℤ, Set.MapsTo (p.F ^ j).val P P) := by
  have h (m : ℤ × ℤ) (x : M) : p.lift (Z q m) x ∈ P ↔
      (p.X ^ m.1).val ((p.F ^ m.2).val x) ∈ P := by
    rw [lift_Z, LinearMap.smul_apply, P.smul_mem_iff_of_isUnit (q ^ weight m).isUnit]
    rfl
  constructor
  · intro hp
    constructor
    · intro i x hx
      simpa using (h (i, 0) x).mp (hp _ hx)
    · intro j x hx
      simpa using (h (0, j) x).mp (hp _ hx)
  · rintro ⟨hu, hv⟩ a x hx
    have hall : (P.compatibleMaps P).comap p.lift.toLinearMap = ⊤ := by
      refine (Submodule.eq_top_iff_forall_basis_mem (basis q)).mpr fun m ↦ ?_
      rw [Submodule.mem_comap, Submodule.mem_compatibleMaps, basis_apply]
      exact fun _ hy ↦ (h m _).mpr (hu _ (hv _ hy))
    have ha : a ∈ (P.compatibleMaps P).comap p.lift.toLinearMap := hall.symm ▸ Submodule.mem_top
    exact ((Submodule.mem_compatibleMaps P P).mp ha) hx
end Operators

namespace Operators

open LinearEquiv LinearMap.GeneralLinearGroup

section

variable {x g : M ≃ₗ[R] M} (h : g * x = smulOfUnit q * x * g)

/-- A pair of linear automorphisms satisfying the quantum torus relation.
The two projections reduce to the given automorphisms. -/
noncomputable def ofLinearEquivs : Operators q (Module.End R M) where
  X := ofLinearEquiv x
  F := ofLinearEquiv g
  relation := by
    apply (generalLinearEquiv R M).injective
    rw [map_mul, map_mul, map_mul]
    exact h

@[simp] theorem ofLinearEquivs_X : (ofLinearEquivs h).X = ofLinearEquiv x := by rfl

@[simp] theorem ofLinearEquivs_F : (ofLinearEquivs h).F = ofLinearEquiv g := by rfl

end

variable (B : Operators q (Module.End R M))

local notation "X" => toLinearEquiv B.X
local notation "F" => toLinearEquiv B.F

/-- The commutation law on linear automorphisms in all signed degrees. -/
theorem F_zpow_mul_X_zpow (i j : ℤ) :
    (F) ^ i * (X) ^ j = smulOfUnit (q ^ (i * j)) * (X) ^ j * (F) ^ i := by
  have he := congrArg (generalLinearEquiv R M) (B.zpow_comm i j)
  rw [map_mul, map_zpow, map_zpow, map_mul, map_mul, map_zpow _ B.X,
    map_zpow _ B.F] at he
  exact he

theorem F_mul_X : (F) * (X) = smulOfUnit q * (X) * (F) := by
  simpa only [one_mul, zpow_one] using B.F_zpow_mul_X_zpow 1 1

theorem F_mul_inv_X : (F) * (X)⁻¹ = smulOfUnit q⁻¹ * (X)⁻¹ * (F) := by
  simpa only [one_mul, zpow_one, zpow_neg_one] using B.F_zpow_mul_X_zpow 1 (-1)

/-- Reversing the coordinate reverses the commutation scalar. -/
theorem mul_inv_of_mul_eq_smulOfUnit {z g : M ≃ₗ[R] M}
    (h : g * z = smulOfUnit q⁻¹ * z * g) :
    g * z⁻¹ = smulOfUnit q * z⁻¹ * g := by
  have he := (Operators.ofLinearEquivs h).F_mul_inv_X
  simpa only [Operators.ofLinearEquivs_X, Operators.ofLinearEquivs_F,
    toLinearEquiv_ofLinearEquiv, inv_inv] using he

end Operators

end QPainleve.IntegralTorus
