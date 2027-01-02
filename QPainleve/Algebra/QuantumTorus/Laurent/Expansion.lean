/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumTorus.Character
public import QPainleve.Algebra.QuantumTorus.Laurent.Shift
public import QPainleve.RingTheory.LaurentSeries.Rescale.Coordinate
import QPainleve.Algebra.Group.Action.Pow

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
    (hp : p ^ s = q) : Operators q (Module.End R M) := by
  let G : M →ₛₗ[(rescale p : R⸨X⸩ →+* R⸨X⸩)] M :=
    { toFun := F, map_add' := map_add F, map_smul' := hF }
  refine ofSemilinear ((unitX : R⸨X⸩ˣ) ^ s).val ?_ ?_
    G F.bijective
    (MulAction.bijective ((unitX : R⸨X⸩ˣ) ^ s))
  · change rescale p ((unitX : R⸨X⸩ˣ) ^ s).val = _
    rw [rescale_val_unitX_zpow, hp, ← PowerSeries.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply, mul_comm]
  · intro r
    change rescale p (algebraMap R R⸨X⸩ r) = _
    rw [TauCeti.LaurentSeries.algebraMap_eq_C, TauCeti.LaurentSeries.rescale_C]

variable (hF : ∀ c : R⸨X⸩, ∀ x, F (c • x) = rescale p c • F x) (hp : p ^ s = q)

@[simp] theorem ofRescale_X_apply (x : M) :
    (ofRescale hF hp).X.val x = (unitX : R⸨X⸩ˣ) ^ s • x := by
  erw [ofRescale, ofSemilinear_X_apply]
  rfl

@[simp] theorem ofRescale_F_apply (x : M) :
    (ofRescale hF hp).F.val x = F x := by
  erw [ofRescale, ofSemilinear_F_apply]
  rfl

@[simp] theorem toLinearEquiv_ofRescale_X :
    toLinearEquiv (ofRescale hF hp).X = z ^ s := by
  ext x
  exact (ofRescale_X_apply hF hp x).trans (coordinate_zpow_apply s x).symm

@[simp] theorem toLinearEquiv_ofRescale_F :
    toLinearEquiv (ofRescale hF hp).F = F := by
  ext x
  exact ofRescale_F_apply hF hp x

/-- The normalized boundary character acts with the global multiplier
and the signed local exponent. -/
@[simp↓] theorem ofRescale_lift_Z_apply (χ : ℤ × ℤ) (x : M) :
    (ofRescale hF hp).lift (Z q χ) x =
      (↑(q ^ weight χ) : R) • (unitX : R⸨X⸩ˣ) ^ (s * χ.1) • (F ^ χ.2) x := by
  rw [← characterAction_apply, characterAction_eq_ordered, toLinearEquiv_ofRescale_X,
    toLinearEquiv_ofRescale_F, ← zpow_mul, ← coordinate_zpow_apply]
  rfl

variable {W : Type*} [AddCommMonoid W] [Module R W] (B : Operators q (Module.End R W))

/-- Intertwining a rescaled pair amounts to compatibility with the signed
coordinate and the given semilinear automorphism. -/
theorem mem_intertwiners_ofRescale_iff (f : W →ₗ[R] M) :
    f ∈ B.intertwiners (ofRescale hF hp) ↔
      (∀ w, f (toLinearEquiv B.X • w) = z ^ s • f w) ∧
      (∀ w, f (toLinearEquiv B.F • w) = F • f w) := by
  rw [mem_intertwiners_iff, and_comm]
  change ((∀ w, f (toLinearEquiv B.X • w) = toLinearEquiv (ofRescale hF hp).X • f w) ∧
    (∀ w, f (toLinearEquiv B.F • w) = toLinearEquiv (ofRescale hF hp).F • f w)) ↔ _
  rw [toLinearEquiv_ofRescale_X, toLinearEquiv_ofRescale_F]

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
  rw [(ofLaurentShift hg).mem_intertwiners_iff_of_laurent_X (ofRescale hF hp)
    (TauCeti.laurentEval ((unitX : R⸨X⸩ˣ) ^ s))
    (fun x ↦ by rw [ofLaurentShift_X]; rfl)
    (fun y ↦ by rw [TauCeti.laurentEval_T_one]; exact ofRescale_X_apply hF hp y), and_comm]
  simp only [Function.Semiconj, ofLaurentShift_F_apply, ofRescale_F_apply]

variable {hF hp B} {f : W →ₗ[R] M}

/-- The Laurent expansion image is stable under every power of the global
coordinate, even if it has a kernel on the source. -/
theorem unitX_zpow_smul_range_of_mem_intertwiners
    (hf : f ∈ B.intertwiners (ofRescale hF hp)) (i : ℤ) :
    (unitX : R⸨X⸩ˣ) ^ (s * i) • Set.range f = Set.range f := by
  rw [zpow_mul]
  exact MulAction.zpow_smul_range (toLinearEquiv B.X).surjective
    (fun w ↦ (((B.mem_intertwiners_iff (ofRescale hF hp) f).mp hf).2 w).trans
      (ofRescale_X_apply hF hp (f w))) i

/-- For either orientation of the coordinate, the intertwiner has
range stable under the local parameter itself. -/
theorem unitX_smul_range_of_mem_intertwiners
    (hf : f ∈ B.intertwiners (ofRescale hF hp)) (hs : s * s = 1) :
    (unitX : R⸨X⸩ˣ) • Set.range f = Set.range f := by
  simpa only [hs, zpow_one] using unitX_zpow_smul_range_of_mem_intertwiners hf s

end QPainleve.IntegralTorus.Operators
