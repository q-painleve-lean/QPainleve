/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Algebra.QuantumPlane.Monomial
public import QPainleve.RingTheory.Ideal.TwoGenerators
public import TauCeti.LinearAlgebra.Basis.AdaptedSubmodule
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.RingTheory.Ideal.Operations

/-!
# The powered Koszul resolution at the origin of the quantum plane

In the convention `xy = q yx`, use right multiplication for maps of
free left modules. The exchange factor in the relation on `x^m, y^n`
is `q^(mn)`. The quotient is free over the base with the ordered
monomials in the complementary rectangle as basis. The maps and
injectivity in degree two make sense for any parameter. Exactness
and the rectangular basis below use a unit.
-/

public noncomputable section

open TauCeti LinearMap

namespace TauCeti.QuantumPlane

section Equations

variable {R : Type*} [CommSemiring R] (q : R) (m n : ℕ)

local notation "A" => QuantumPlane q
local notation "X" => x q
local notation "Y" => y q

/-- The equation map on the free module of rank two. -/
def koszulOne : A × A →ₗ[A] A :=
  (mulRight A (X ^ m)).coprod (mulRight A (Y ^ n))

@[simp] theorem koszulOne_apply (v : A × A) :
    koszulOne q m n v = v.1 * X ^ m + v.2 * Y ^ n := by rfl

end Equations

section Differentials

variable {R : Type*} [CommRing R] (q : R) (m n : ℕ)

local notation "A" => QuantumPlane q
local notation "X" => x q
local notation "Y" => y q

/-- The relation, with the exchange factor on the first component. -/
def koszulTwo : A →ₗ[A] A × A :=
  (mulRight A (q ^ (m * n) • Y ^ n)).prod (-mulRight A (X ^ m))

@[simp] theorem koszulTwo_apply (a : A) :
    koszulTwo q m n a = (q ^ (m * n) • (a * Y ^ n), -(a * X ^ m)) := by
  rw [← mul_smul_comm]
  rfl

private theorem exchange :
    (q ^ (m * n) • Y ^ n) * X ^ m = X ^ m * Y ^ n := by
  rw [smul_mul_assoc, x_pow_mul_y_pow]

@[simp] theorem koszulOne_comp_koszulTwo :
    koszulOne q m n ∘ₗ koszulTwo q m n = 0 :=
  Ideal.coprod_mulRight_comp_prod_eq_zero (exchange q m n)

/-- The first arrow in the resolution is injective, including for exponent zero. -/
theorem koszulTwo_injective : Function.Injective (koszulTwo q m n) := by
  intro u v h
  rw [koszulTwo_apply, koszulTwo_apply, Prod.mk.injEq, neg_inj] at h
  exact isRightRegular_x_pow q m h.2

end Differentials

section Rectangle

variable {R : Type*} [CommSemiring R] (q : Rˣ) (m n : ℕ)

local notation "A" => QuantumPlane (q : R)
local notation "B" => basis (q : R)
local notation "X" => x (q : R)
local notation "Y" => y (q : R)

/-- Equations of the rectangular thickening at the origin. -/
def rectangleIdeal : Ideal A := Ideal.span {X ^ m} ⊔ Ideal.span {Y ^ n}

/-- The two coordinate powers cut out the rectangle as a sum of principal left ideals. -/
theorem rectangleIdeal_def :
    rectangleIdeal q m n = Ideal.span {X ^ m} ⊔ Ideal.span {Y ^ n} := by rfl

/-- A representative dies in the rectangular quotient precisely when
it is a left linear combination of the two equations. -/
theorem mem_rectangleIdeal_iff (z : A) :
    z ∈ rectangleIdeal q m n ↔ ∃ a b : A, a * X ^ m + b * Y ^ n = z := by
  rw [rectangleIdeal_def, ← Ideal.span_insert, Ideal.mem_span_pair]

instance : (rectangleIdeal q m n).IsTwoSided := by
  rw [rectangleIdeal_def, ← Ideal.span_singleton_pow, ← Ideal.span_singleton_pow]
  infer_instance

/-- Increasing either bound decreases the defining ideal. -/
theorem rectangleIdeal_le {m n m' n' : ℕ} (hm : m ≤ m') (hn : n ≤ n') :
    rectangleIdeal q m' n' ≤ rectangleIdeal q m n := by
  simpa only [rectangleIdeal_def, Ideal.span_singleton_pow] using sup_le_sup
    (Ideal.pow_le_pow_right (I := Ideal.span {X}) hm)
    (Ideal.pow_le_pow_right (I := Ideal.span {Y}) hn)

/-- The two principal ideals cut out the complement of the rectangle in
the ordered basis. The exponents in this basis are in `(y, x)` order. -/
theorem restrictScalars_rectangleIdeal :
    (rectangleIdeal q m n).restrictScalars R =
      Submodule.span R ((B) '' (Set.Ici (0, m) ∪ Set.Ici (n, 0))) := by
  rw [Set.image_union, Submodule.span_union, ← restrictScalars_span_basis,
    ← restrictScalars_span_basis, rectangleIdeal_def, Submodule.restrictScalars_sup,
    basis_apply, basis_apply, pow_zero, one_mul, pow_zero, mul_one]

/-- A monomial outside the rectangle belongs to the defining ideal. -/
theorem monomial_mem_rectangleIdeal {i j : ℕ} (h : m ≤ j ∨ n ≤ i) :
    Y ^ i * X ^ j ∈ rectangleIdeal q m n := by
  rw [← Submodule.restrictScalars_mem R, restrictScalars_rectangleIdeal, ← basis_apply]
  exact Submodule.subset_span
    ⟨(i, j), h.imp (fun hj ↦ ⟨Nat.zero_le _, hj⟩) (fun hi ↦ ⟨hi, Nat.zero_le _⟩), rfl⟩

/-- Lift the boundary filtration of the rectangular quotient to the plane. -/
def rectangleLayer (l : ℕ) : Ideal A :=
  Ideal.span {X * Y} ^ l ⊔ rectangleIdeal q m n

/-- The preimage of a layer is obtained by adjoining the indicated
power of the boundary ideal to the equations of the rectangle. -/
theorem rectangleLayer_def (l : ℕ) :
    rectangleLayer q m n l = Ideal.span {X * Y} ^ l ⊔ rectangleIdeal q m n := by rfl

/-- Modulo the rectangle equations, the layer consists of left multiples of
the ordered boundary monomial. -/
theorem mem_rectangleLayer_iff (l : ℕ) (z : A) :
    z ∈ rectangleLayer q m n l ↔
      ∃ a : A, ∃ b ∈ rectangleIdeal q m n, z = a * (Y ^ l * X ^ l) + b := by
  rw [rectangleLayer_def, span_xy_pow, basis_apply]
  simpa only [Ideal.span_insert, Ideal.span_eq] using
    (Ideal.mem_span_insert (s := (rectangleIdeal q m n : Set A)) (x := z) (y := Y ^ l * X ^ l))

@[simp] theorem rectangleLayer_zero : rectangleLayer q m n 0 = ⊤ := by
  rw [rectangleLayer, Submodule.pow_zero, Ideal.one_eq_top, top_sup_eq]

/-- The preimages form a descending filtration. -/
theorem rectangleLayer_antitone : Antitone (rectangleLayer q m n) :=
  fun _ _ h ↦ sup_le_sup_right (Ideal.pow_le_pow_right h) _

/-- Each layer modulo the next is a module over the boundary quotient. -/
theorem span_xy_mul_rectangleLayer_le (l : ℕ) :
    Ideal.span {X * Y} * rectangleLayer q m n l ≤ rectangleLayer q m n (l + 1) := by
  have : (Ideal.span {X * Y}).IsTwoSided := by
    rw [span_xy]
    exact isTwoSided_span_basis q _
  rw [rectangleLayer, rectangleLayer, Ideal.mul_sup, Ideal.IsTwoSided.pow_succ]
  exact sup_le_sup le_rfl Ideal.mul_le_right

/-- The filtration terminates after at most the smaller side length. -/
theorem rectangleLayer_eq_of_le {l : ℕ} (h : min m n ≤ l) :
    rectangleLayer q m n l = rectangleIdeal q m n := by
  rw [rectangleLayer, sup_eq_right, span_xy_pow, Ideal.span_singleton_le_iff_mem, basis_apply]
  exact monomial_mem_rectangleIdeal q m n (min_le_iff.mp h)

/-- The length bound is sharp over every nonzero coefficient semiring. -/
theorem rectangleLayer_eq_iff [Nontrivial R] (l : ℕ) :
    rectangleLayer q m n l = rectangleIdeal q m n ↔ min m n ≤ l := by
  rw [rectangleLayer, sup_eq_right, span_xy_pow, Ideal.span_singleton_le_iff_mem,
    ← Submodule.restrictScalars_mem R, restrictScalars_rectangleIdeal, (B).self_mem_span_image]
  simp [min_le_iff]

end Rectangle

variable {R : Type*} [CommRing R] (q : Rˣ) (m n : ℕ)

local notation "A" => QuantumPlane (q : R)
local notation "B" => basis (q : R)
local notation "X" => x (q : R)
local notation "Y" => y (q : R)

/-- Every relation between the two powers is generated by the exchange relation. -/
theorem exact_koszulTwo_koszulOne :
    Function.Exact (koszulTwo (q : R) m n) (koszulOne (q : R) m n) := by
  refine (Ideal.exact_prod_coprod_mulRight_iff
    (isRightRegular_x_pow (q : R) m)
    (((isRightRegular_y_iff (q : R)).mpr q.isRegular.right).pow n)
    (exchange (q : R) m n)).mpr ?_
  rw [span_pow_x_inf_span_pow_y, smul_mul_assoc, Algebra.smul_def,
    Ideal.span_singleton_mul_left_unit ((q.isUnit.pow _).map (algebraMap R (A)))]

/-- The cokernel of the equation map is the rectangular thickening. -/
theorem exact_koszulOne_mkQ :
    Function.Exact (koszulOne (q : R) m n) (rectangleIdeal q m n).mkQ := by
  rw [LinearMap.exact_iff, Submodule.ker_mkQ, rectangleIdeal_def, koszulOne, range_coprod]
  exact (congrArg₂ (· ⊔ ·) (range_toSpanSingleton (R := A) (X ^ m))
    (range_toSpanSingleton (R := A) (Y ^ n))).symm

private def rectangleEquiv :
    ↥((Set.Ici (0, m) ∪ Set.Ici (n, 0) : Set (ℕ × ℕ))ᶜ) ≃ Fin n × Fin m where
  toFun := by
    rintro ⟨⟨j, k⟩, h⟩
    have ht : k < m ∧ j < n := by simpa using h
    exact (⟨j, ht.2⟩, ⟨k, ht.1⟩)
  invFun i := ⟨(i.1.val, i.2.val), by simp [i.1.isLt, i.2.isLt]⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ordered monomials with the two exponents below their bounds. -/
def rectangleBasis : Module.Basis (Fin n × Fin m) R (A ⧸ rectangleIdeal q m n) :=
  ((B).adaptedQuotient (restrictScalars_rectangleIdeal q m n)).reindex (rectangleEquiv m n)

@[simp] theorem rectangleBasis_apply (i : Fin n) (j : Fin m) :
    rectangleBasis q m n (i, j) = (rectangleIdeal q m n).mkQ (Y ^ i.val * X ^ j.val) := by
  rw [rectangleBasis, Module.Basis.reindex_apply, Module.Basis.adaptedQuotient_apply]
  exact congrArg (rectangleIdeal q m n).mkQ (basis_apply _ _ _)

/-- Over any nonzero base the rectangular quotient has rank `mn`. -/
theorem finrank_quotient_rectangleIdeal [Nontrivial R] :
    Module.finrank R (A ⧸ rectangleIdeal q m n) = m * n := by
  rw [Module.finrank_eq_card_basis (rectangleBasis q m n), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]

/-- A monomial outside the rectangle dies under the augmentation. -/
theorem mkQ_monomial_eq_zero {i j : ℕ} (h : m ≤ j ∨ n ≤ i) :
    (rectangleIdeal q m n).mkQ (Y ^ i * X ^ j) = 0 := by
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact monomial_mem_rectangleIdeal q m n h

end TauCeti.QuantumPlane
