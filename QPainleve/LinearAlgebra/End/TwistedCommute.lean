/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import TauCeti.Algebra.Group.Action.SemiconjBy
import Mathlib.Algebra.Ring.Subsemiring.Basic

/-!
# Twisted commutation with integer powers of a linear automorphism
-/

public section

namespace LinearEquiv

open scoped IsMulCommutative

/-- If an automorphism commutes past an endomorphism up to a unit scalar, the
integer powers commute up to the corresponding powers of that scalar. -/
theorem zpow_apply_eq_smul_of_apply_eq_smul {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {F : M ≃ₗ[R] M} {X : M →ₗ[R] M} {q : Rˣ}
    (hw : ∀ x, F (X x) = (q : R) • X (F x)) (l : ℤ) (x : M) :
    (F ^ l) (X x) = (↑(q ^ l) : R) • X ((F ^ l) x) := by
  -- The scalar need not be central in R. Restrict to the commuting pair q, q⁻¹.
  let S := Subsemiring.closure ({(q : R), ↑q⁻¹} : Set R)
  have : IsMulCommutative S :=
    Subsemiring.isMulCommutative_closure (Set.pairwise_pair.mpr fun _ ↦
      ⟨show Commute (q : R) ↑q⁻¹ from by rw [Commute, SemiconjBy, Units.mul_inv, Units.inv_mul],
        by rw [Commute, SemiconjBy, Units.inv_mul, Units.mul_inv]⟩)
  let u : Sˣ :=
    ⟨⟨q, Subsemiring.subset_closure (by simp)⟩, ⟨↑q⁻¹, Subsemiring.subset_closure (by simp)⟩,
      Subtype.ext (Units.mul_inv q), Subtype.ext (Units.inv_mul q)⟩
  let e := LinearMap.GeneralLinearGroup.generalLinearEquiv S M
  let H := F.restrictScalars S
  let Y := X.restrictScalars S
  have he : (↑(e.symm H) : Module.End S M) * Y = u • (Y * (↑(e.symm H) : Module.End S M)) :=
    LinearMap.ext hw
  have hl := TauCeti.zpow_mul_eq_smul_of_mul_eq_smul_left he l
  have hm : (↑(e.symm H ^ l) : Module.End S M) = (H ^ l).toLinearMap := by
    rw [← map_zpow]
    rfl
  rw [hm] at hl
  have hpow : H ^ l = (F ^ l).restrictScalars S := by
    let r : (M ≃ₗ[R] M) →* M ≃ₗ[S] M := ⟨⟨fun f ↦ f.restrictScalars S, rfl⟩, fun _ _ ↦ rfl⟩
    exact (map_zpow r F l).symm
  have hu : (↑(u ^ l) : S).val = (↑(q ^ l) : R) := by
    have he : Units.map S.subtype.toMonoidHom u = q := Units.ext rfl
    rw [← he, ← map_zpow, Units.coe_map]
    rfl
  rw [hpow] at hl
  rw [← hu]
  exact LinearMap.congr_fun hl x

end LinearEquiv
