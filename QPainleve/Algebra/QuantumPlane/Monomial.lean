/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Order.Monoid.Canonical.Basic
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Sub.Prod
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.LinearIndependent.Basic
import TauCeti.LinearAlgebra.Span.UnitsSMul

/-!
# Principal monomial ideals in the quantum plane

In the ordered basis indexed by the exponents of `y` and `x`, multiplication
by a monomial translates each basis index and rescales it by a unit. Thus
the principal left ideal is a coordinate submodule for the product order.
-/

public noncomputable section

open TauCeti Submodule LinearMap

namespace TauCeti.QuantumPlane

variable {R : Type*} [CommSemiring R] (q : Rˣ)

local notation "A" => QuantumPlane (q : R)
local notation "B" => basis (q : R)

/-- The power of the twist in a single crossing detects right regularity
of the monomial, even when the parameter is not a unit. -/
@[simp] theorem isRightRegular_basis_iff (t : R) (d : ℕ × ℕ) :
    IsRightRegular (basis t d) ↔ IsRightRegular (t ^ d.1) := by
  constructor
  · intro h a b hab
    change a * t ^ d.1 = b * t ^ d.1 at hab
    apply (basis t).linearIndependent.smul_left_injective (0, 1)
    apply h
    change (a • basis t (0, 1)) * basis t d = (b • basis t (0, 1)) * basis t d
    rw [smul_mul_assoc, smul_mul_assoc, basis_mul_basis _ 0 1 d.1 d.2,
      one_mul, smul_smul, smul_smul, hab]
  · intro h
    change Function.Injective (mulRight R (basis t d))
    rw [← (basis t).constr_self R (mulRight R (basis t d))]
    apply (basis t).injective_constr_of_linearIndependent
    have he : mulRight R (basis t d) ∘ basis t =
        (fun i : ℕ × ℕ ↦ (t ^ d.1) ^ i.2) • (basis t ∘ (· + d)) := by
      funext i
      change basis t i * basis t d = (t ^ d.1) ^ i.2 • basis t (i + d)
      rw [← pow_mul, Nat.mul_comm]
      exact basis_mul_basis _ _ _ _ _
    change LinearIndependent R (mulRight R (basis t d) ∘ basis t)
    rw [he]
    exact ((basis t).linearIndependent.comp _ (add_left_injective d)).smul_of_isRightRegular
      fun i ↦ h.pow i.2

/-- As a base module, the principal left ideal consists of all monomials
whose two exponents dominate those of the generator. -/
theorem restrictScalars_span_basis (d : ℕ × ℕ) :
    (Ideal.span {B d}).restrictScalars R = span R ((B) '' Set.Ici d) := by
  have hr : (Ideal.span {B d}).restrictScalars R = range (mulRight R (B d)) := by
    have e := congrArg (Submodule.restrictScalars R)
      (LinearMap.span_singleton_eq_range (A) (A) (B d))
    rw [← range_restrictScalars] at e
    exact e
  rw [hr, (B).range_eq_span_comp, ← Set.range_add_eq_image_Ici]
  change span R (Set.range fun i : ℕ × ℕ ↦ B (i.1, i.2) * B (d.1, d.2)) = _
  simpa only [Set.image_univ, basis_mul_basis, ← Prod.mk_add_mk,
    Units.smul_def, Units.val_pow_eq_pow_val] using
    span_image_units_smul (fun i ↦ B (i + d)) (fun i ↦ q ^ (i.2 * d.1)) Set.univ

/-- Divisibility on the right is detected on the support in the ordered basis. -/
theorem mem_span_basis_iff (d : ℕ × ℕ) (a : A) :
    a ∈ Ideal.span {B d} ↔ ↑((B).repr a).support ⊆ Set.Ici d := by
  rw [← restrictScalars_mem R, restrictScalars_span_basis, Module.Basis.mem_span_image]

/-- Intersection corresponds to componentwise maximum, also over rings with zero divisors. -/
theorem span_basis_inf_span_basis (d e : ℕ × ℕ) :
    Ideal.span {B d} ⊓ Ideal.span {B e} = Ideal.span {B (d ⊔ e)} := by
  apply Submodule.restrictScalars_injective R _ _
  rw [Submodule.restrictScalars_inf, restrictScalars_span_basis, restrictScalars_span_basis,
    restrictScalars_span_basis, ← (B).linearIndependent.span_image_inter, Set.Ici_inter_Ici]

/-- A left multiple of a monomial remains one after right multiplication. -/
theorem isTwoSided_span_basis (d : ℕ × ℕ) : (Ideal.span {B d}).IsTwoSided := by
  have h : range (mulLeft R (B d)) = (Ideal.span {B d}).restrictScalars R := by
    rw [(B).range_eq_span_comp, restrictScalars_span_basis, ← Set.range_add_eq_image_Ici]
    change span R (Set.range fun i : ℕ × ℕ ↦ B (d.1, d.2) * B (i.1, i.2)) = _
    simpa only [Set.image_univ, basis_mul_basis, ← Prod.mk_add_mk,
      add_comm d, Units.smul_def, Units.val_pow_eq_pow_val] using
      span_image_units_smul (fun i ↦ B (d + i)) (fun i ↦ q ^ (d.2 * i.1)) Set.univ
  constructor
  intro a b ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (h.le ⟨b, rfl⟩)

instance isTwoSided_span_x : (Ideal.span {x (q : R)}).IsTwoSided := by
  rw [x_eq_basis]
  exact isTwoSided_span_basis q _

instance isTwoSided_span_y : (Ideal.span {y (q : R)}).IsTwoSided := by
  rw [y_eq_basis]
  exact isTwoSided_span_basis q _

/-- Products add exponent vectors, since the exchange coefficient is a unit. -/
theorem span_basis_mul_span_basis (d e : ℕ × ℕ) :
    Ideal.span {B d} * Ideal.span {B e} = Ideal.span {B (d + e)} := by
  have := isTwoSided_span_basis q d
  rw [Ideal.span_singleton_mul_span_singleton, basis_mul_basis _ d.1 d.2 e.1 e.2,
    Algebra.smul_def, Ideal.span_singleton_mul_left_unit
      ((q.isUnit.pow _).map (algebraMap R (A)))]
  rfl

/-- Exchanging the generators leaves the boundary ideal unchanged. -/
theorem span_xy : Ideal.span {x (q : R) * y (q : R)} = Ideal.span {B (1, 1)} := by
  have := isTwoSided_span_basis q (0, 1)
  rw [x_eq_basis, y_eq_basis, ← Ideal.span_singleton_mul_span_singleton,
    span_basis_mul_span_basis]
  rfl

/-- Powers of the boundary ideal cut out translated quadrants. -/
theorem span_xy_pow (l : ℕ) :
    Ideal.span {x (q : R) * y (q : R)} ^ l = Ideal.span {B (l, l)} := by
  induction l with
  | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, basis_zero_zero, Ideal.span_singleton_one]
  | succ l ih =>
    rw [Submodule.pow_succ, ih, span_xy, span_basis_mul_span_basis]
    rfl

/-- The horizontal axis has exchange factor one for every parameter.
The quantum plane exposes the generator through its ordered basis. -/
@[simp] theorem isRightRegular_x_pow (t : R) (m : ℕ) : IsRightRegular (x t ^ m) := by
  simpa only [basis_apply, pow_zero, one_mul] using
    (isRightRegular_basis_iff t (0, m)).mpr (by rw [pow_zero]; exact isRegular_one.right)

/-- Cancelling the polynomial variable on the right is equivalent to
cancelling the twist in the coefficient ring. -/
@[simp] theorem isRightRegular_y_iff (t : R) : IsRightRegular (y t) ↔ IsRightRegular t := by
  rw [y_eq_basis, isRightRegular_basis_iff, pow_one]

/-- The order of the exponents is chosen so that no exchange factor is present. -/
theorem span_pow_x_inf_span_pow_y (m n : ℕ) :
    Ideal.span {x (q : R) ^ m} ⊓ Ideal.span {y (q : R) ^ n} =
      Ideal.span {y (q : R) ^ n * x (q : R) ^ m} := by
  have hs : ((0, m) : ℕ × ℕ) ⊔ (n, 0) = (n, m) := by ext <;> simp
  simpa only [hs, basis_apply,
    pow_zero, one_mul, mul_one] using span_basis_inf_span_basis q (0, m) (n, 0)

end TauCeti.QuantumPlane
