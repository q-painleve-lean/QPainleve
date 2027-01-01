/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Character
public import QPainleve.Algebra.QuantumTorus.Laurent.Shift
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
import QPainleve.Algebra.Group.Commute

/-!
# Quantum torus actions on Laurent series modules

For an operator semilinear under rescaling by `p`, use the `s`-th power
of the local parameter as the global coordinate. This gives multiplier
`p ^ s`, including for the inverse coordinate at infinity.
-/

public noncomputable section

open scoped LaurentSeries Pointwise
open LinearEquiv LinearMap.GeneralLinearGroup TauCeti.LaurentSeries

namespace QPainleve.IntegralTorus.Operators

open QPainleve.LaurentSeries

variable {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    [Module R⸨X⸩ M] [IsScalarTower R R⸨X⸩ M] {p q : Rˣ} {s : ℤ} {F : M ≃ₗ[R] M}

local notation "z" => coordinate R M

/-- Regard the rescaled operator as the second generator of the quantum
torus, with first generator the prescribed power of the local parameter. -/
def ofRescale (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x)
    (hp : p ^ s = q) : Operators q (Module.End R M) where
  X := ofLinearEquiv (z ^ s)
  F := ofLinearEquiv F
  relation := by
    have h := Commute.zpow_mul_zpow_of_mul_eq (smulOfUnit_commute p z)
      (smulOfUnit_commute p F) (mul_coordinate hF) 1 s
    rw [zpow_one, one_mul, smulOfUnit_zpow, hp] at h
    exact (generalLinearEquiv R M).injective (by rw [map_mul, map_mul, map_mul]; exact h)

variable (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) (hp : p ^ s = q)

@[simp] theorem toLinearEquiv_ofRescale_X :
    toLinearEquiv (ofRescale hF hp).X = z ^ s := by rfl

@[simp] theorem toLinearEquiv_ofRescale_F :
    toLinearEquiv (ofRescale hF hp).F = F := by rfl

@[simp] theorem ofRescale_X_apply (x : M) :
    (ofRescale hF hp).X.val x = (unitX : R⸨X⸩ˣ) ^ s • x :=
  coordinate_zpow_apply s x

@[simp] theorem ofRescale_F_apply (x : M) :
    (ofRescale hF hp).F.val x = F x := by rfl

/-- The normalized boundary character acts with the global multiplier
and the signed local exponent. -/
theorem ofRescale_lift_Z_apply (i j : ℤ) (x : M) :
    (ofRescale hF hp).lift (Z q (i, j)) x =
      (↑(q ^ weight (i, j)) : R) • (unitX : R⸨X⸩ˣ) ^ (s * i) • (F ^ j) x := by
  rw [← characterAction_apply, characterAction_eq_ordered, toLinearEquiv_ofRescale_X,
    toLinearEquiv_ofRescale_F, ← zpow_mul, ← coordinate_zpow_apply]
  rfl

variable {W : Type*} [AddCommMonoid W] [Module R W] (B : Operators q (Module.End R W))

/-- The two equations for a Laurent expansion, without requiring that the
map to an individual punctured factor be injective. -/
theorem mem_intertwiners_ofRescale_iff (f : W →ₗ[R] M) :
    f ∈ B.intertwiners (ofRescale hF hp) ↔
      (∀ w, f (B.F.val w) = F (f w)) ∧
      (∀ w, f (B.X.val w) = (unitX : R⸨X⸩ˣ) ^ s • f w) := by
  simp only [mem_intertwiners_iff, Function.Semiconj, ofRescale_F_apply, ofRescale_X_apply]

open scoped LaurentPolynomial

/-- For Laurent sections, intertwining is exactly horizontality and linearity
through the Laurent evaluation at the signed coordinate. -/
theorem mem_intertwiners_ofLaurentShift_ofRescale_iff
    [Module R[T;T⁻¹] W] [IsScalarTower R R[T;T⁻¹] W]
    {g : W →ₛₗ[(LaurentPolynomial.rescaleEquiv q : R[T;T⁻¹] →+* R[T;T⁻¹])] W}
    (hg : Function.Bijective g) (f : W →ₗ[R] M) :
    f ∈ (ofLaurentShift hg).intertwiners (ofRescale hF hp) ↔
      (∀ w, f (g w) = F (f w)) ∧
      (∀ a : R[T;T⁻¹], ∀ w, f (a • w) = TauCeti.laurentEval ((unitX : R⸨X⸩ˣ) ^ s) a • f w) := by
  simp only [mem_intertwiners_ofRescale_iff, ofLaurentShift_F_apply, ofLaurentShift_X]
  apply and_congr_right
  intro _
  refine ⟨TauCeti.map_smul_eq_laurentEval_smul _ f, fun h w ↦ ?_⟩
  specialize h (LaurentPolynomial.T 1) w
  rw [TauCeti.laurentEval_T_one] at h
  exact h

variable {hF hp B} {f : W →ₗ[R] M}

/-- The Laurent expansion image is stable under every power of the global
coordinate, even if it has a kernel on the source. -/
theorem unitX_zpow_smul_range_of_mem_intertwiners
    (hf : f ∈ B.intertwiners (ofRescale hF hp)) (i : ℤ) :
    (unitX : R⸨X⸩ˣ) ^ (s * i) • Set.range f = Set.range f := by
  have he := ordered_zpow_smul_range hf i 0 1
  rw [zpow_one, zpow_zero, mul_one, toLinearEquiv_ofRescale_X, ← zpow_mul] at he
  rw [← Set.image_smul]
  change (fun x ↦ (unitX : R⸨X⸩ˣ) ^ (s * i) • x) '' Set.range f = _
  rw [← funext (coordinate_zpow_apply (s * i))]
  exact congrArg SetLike.coe he

end QPainleve.IntegralTorus.Operators
