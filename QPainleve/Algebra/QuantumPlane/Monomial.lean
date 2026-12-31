/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.QuantumGroups.QuantumPlane.Basic
public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Order.Monoid.Prod
import TauCeti.RingTheory.Ideal.Operations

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
theorem isRightRegular_basis_iff (t : R) (d : ℕ × ℕ) :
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
    ext a
    rw [restrictScalars_mem, Ideal.mem_span_singleton', mem_range]
    rfl
  have hs : Set.Ici d = Set.range (· + d) := by
    ext i
    simp only [Set.mem_Ici, le_iff_exists_add', Set.mem_range, eq_comm]
  rw [hr, ← Submodule.map_top, ← (B).span_eq, Submodule.map_span, hs, ← Set.range_comp,
    ← Set.range_comp, span_range_eq_iSup, span_range_eq_iSup]
  congr 1
  funext i
  change R ∙ (B i * B d) = R ∙ B (i + d)
  rw [basis_mul_basis _ i.1 i.2 d.1 d.2, span_singleton_smul_eq (q.isUnit.pow _)]
  rfl

/-- Divisibility on the right is detected on the support in the ordered basis. -/
theorem mem_span_basis_iff (d : ℕ × ℕ) (a : A) :
    a ∈ Ideal.span {B d} ↔ ↑((B).repr a).support ⊆ Set.Ici d := by
  rw [← restrictScalars_mem R, restrictScalars_span_basis, Module.Basis.mem_span_image]

/-- Intersection corresponds to componentwise maximum, also over rings with zero divisors. -/
theorem span_basis_inf_span_basis (d e : ℕ × ℕ) :
    Ideal.span {B d} ⊓ Ideal.span {B e} = Ideal.span {B (d ⊔ e)} := by
  ext a
  rw [Submodule.mem_inf, mem_span_basis_iff, mem_span_basis_iff, mem_span_basis_iff,
    ← Set.Ici_inter_Ici, Set.subset_inter_iff]

/-- A left multiple of a monomial remains one after right multiplication. -/
theorem span_basis_isTwoSided (d : ℕ × ℕ) : (Ideal.span {B d}).IsTwoSided := by
  have h : range (mulLeft R (B d)) ≤ (Ideal.span {B d}).restrictScalars R := by
    rw [← Submodule.map_top, ← (B).span_eq, Submodule.map_span,
      restrictScalars_span_basis, span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change B d * B i ∈ span R ((B) '' Set.Ici d)
    rw [basis_mul_basis _ d.1 d.2 i.1 i.2]
    have hi : d ≤ d + i := le_iff_exists_add.mpr ⟨i, rfl⟩
    exact Submodule.smul_mem _ _ (subset_span ⟨d + i, hi, rfl⟩)
  constructor
  intro a b ha
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [mul_assoc]
  exact Ideal.mul_mem_left _ _ (h ⟨b, rfl⟩)

instance span_x_isTwoSided : (Ideal.span {x (q : R)}).IsTwoSided := by
  rw [x_eq_basis]
  exact span_basis_isTwoSided q _

instance span_y_isTwoSided : (Ideal.span {y (q : R)}).IsTwoSided := by
  rw [y_eq_basis]
  exact span_basis_isTwoSided q _

/-- Products add exponent vectors, since the exchange coefficient is a unit. -/
theorem span_basis_mul_span_basis (d e : ℕ × ℕ) :
    Ideal.span {B d} * Ideal.span {B e} = Ideal.span {B (d + e)} := by
  have := span_basis_isTwoSided q d
  rw [Ideal.span_singleton_mul_span_singleton, basis_mul_basis _ d.1 d.2 e.1 e.2,
    Algebra.smul_def, Ideal.span_singleton_mul_left_unit
      ((q.isUnit.pow _).map (algebraMap R (A)))]
  rfl

/-- Exchanging the generators leaves the boundary ideal unchanged. -/
theorem span_xy : Ideal.span {x (q : R) * y (q : R)} = Ideal.span {B (1, 1)} := by
  have := span_basis_isTwoSided q (0, 1)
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

/-- The Ore variable is right regular for every parameter. -/
theorem isRightRegular_x (t : R) : IsRightRegular (x t) := by
  rw [x_eq_basis, isRightRegular_basis_iff, pow_zero]
  exact isRegular_one.right

/-- Cancelling the polynomial variable on the right is equivalent to
cancelling the twist in the coefficient ring. -/
theorem isRightRegular_y_iff (t : R) : IsRightRegular (y t) ↔ IsRightRegular t := by
  rw [y_eq_basis, isRightRegular_basis_iff, pow_one]

/-- The order of the exponents is chosen so that no exchange factor is present. -/
theorem span_pow_x_inf_span_pow_y (m n : ℕ) :
    Ideal.span {x (q : R) ^ m} ⊓ Ideal.span {y (q : R) ^ n} =
      Ideal.span {y (q : R) ^ n * x (q : R) ^ m} := by
  have hs : ((0, m) : ℕ × ℕ) ⊔ (n, 0) = (n, m) := by ext <;> simp
  simpa only [hs, basis_apply,
    pow_zero, one_mul, mul_one] using span_basis_inf_span_basis q (0, m) (n, 0)

end TauCeti.QuantumPlane
