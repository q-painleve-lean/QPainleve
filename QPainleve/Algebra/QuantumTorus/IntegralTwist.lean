/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
public import QPainleve.Algebra.MonoidAlgebra.Twisted.BaseChange
import QPainleve.Algebra.Group.Commute
import QPainleve.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Divisibility.Prod
import TauCeti.LinearAlgebra.Determinant.Prod
public import QPainleve.LinearAlgebra.Determinant.Dual.Basic

/-!
# Integral twist of the plane quantum torus

In positive coordinates on the character lattice, the parity correction makes the
alternating half-determinant twist integral. Two changes of basis identify this
algebra with the ordered torus and, given a square root, the alternating torus.
-/

public noncomputable section

open TauCeti Multiplicative

namespace QPainleve.IntegralTorus

open Classical in
/-- The correction is supported on weights that are nonzero modulo two. -/
def parity {M : Type*} [Add M] (m : M) : ℤ := if Even m then 0 else 1

/-- Compute parity with any decision procedure for divisibility by two. -/
theorem parity_eq {M : Type*} [Add M] (m : M) [Decidable (Even m)] :
    parity m = if Even m then 0 else 1 := by unfold parity; split_ifs <;> rfl

@[simp] theorem parity_of_even {M : Type*} [Add M] {m : M} (hm : Even m) :
    parity m = 0 := by simp [parity, hm]

@[simp] theorem parity_of_not_even {M : Type*} [Add M] {m : M} (hm : ¬ Even m) :
    parity m = 1 := by simp [parity, hm]

/-- The parity vanishes exactly on doubles. -/
theorem parity_eq_zero_iff {M : Type*} [Add M] (m : M) : parity m = 0 ↔ Even m := by
  by_cases hm : Even m <;> simp [hm]

@[simp] theorem parity_map {M N : Type*} [Add M] [Add N] (e : M ≃+ N) (m : M) :
    parity (e m) = parity m := by
  classical
  have he : Even (e m) ↔ Even m :=
    ⟨fun ⟨x, h⟩ ↦ ⟨e.symm x, by simpa using congrArg e.symm h⟩,
      fun ⟨x, h⟩ ↦ ⟨e x, by rw [h, map_add]⟩⟩
  rw [parity_eq, parity_eq m, he]

@[simp] theorem parity_neg {M : Type*} [AddCommGroup M] (m : M) : parity (-m) = parity m :=
  parity_map (AddEquiv.neg _) m

/-- The parity correction, zero precisely on twice the lattice. -/
def ε (m : ℤ × ℤ) : ℤ := if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then 0 else 1

theorem ε_def (m : ℤ × ℤ) :
    ε m = if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then 0 else 1 := (rfl)

theorem ε_eq_zero_iff (m : ℤ × ℤ) : ε m = 0 ↔ Even m := by
  rw [ε_def]
  simp only [ite_eq_left_iff, one_ne_zero, imp_false, not_not, ← Int.even_iff]
  rw [even_iff_two_dvd, even_iff_two_dvd, even_iff_two_dvd, prod_dvd_iff]
  rfl

@[simp] theorem ε_zero : ε 0 = 0 := by decide

@[simp] theorem ε_map (e : (ℤ × ℤ) ≃+ (ℤ × ℤ)) (m : ℤ × ℤ) : ε (e m) = ε m := by
  have h : ε (e m) = 0 ↔ ε m = 0 := by
    rw [ε_eq_zero_iff, ε_eq_zero_iff]
    exact IsSquare.map_iff (a := ofAdd m) (AddEquiv.toMultiplicative e)
  rw [ε_def, ε_def] at h ⊢
  split_ifs at * <;> omega

@[simp] theorem ε_neg (m : ℤ × ℤ) : ε (-m) = ε m :=
  ε_map (AddEquiv.neg _) m

/-- The parity correction is one outside the doubled lattice. -/
theorem ε_of_not_even {v : ℤ × ℤ} (h : ¬ Even v) : ε v = 1 := by
  rw [← ε_eq_zero_iff, ε_def] at h
  rw [ε_def, ite_eq_right (fun he ↦ h (ite_eq_left he))]

/-- The computable correction on a pair of integers is the intrinsic parity. -/
theorem ε_eq_parity (m : ℤ × ℤ) : ε m = parity m := by
  by_cases hm : Even m
  · rw [parity_of_even hm, ε_eq_zero_iff]
    exact hm
  · rw [parity_of_not_even hm, ε_of_not_even hm]

/-- The parity correction is one on a primitive character. -/
theorem ε_of_isCoprime {a m : ℤ} (h : IsCoprime a m) : ε (a, m) = 1 :=
  ε_of_not_even (h.not_even_prod (by decide))

/-- Power of the multiplier in the ordered expression for a normalized monomial. -/
def weight (m : ℤ × ℤ) : ℤ := (m.1 * m.2 - m.1 + m.2 - ε m) / 2

theorem weight_def (m : ℤ × ℤ) :
    weight m = (m.1 * m.2 - m.1 + m.2 - ε m) / 2 := (rfl)

@[simp] theorem weight_zero : weight 0 = 0 := by decide

@[simp] theorem weight_x : weight (1, 0) = -1 := by decide

@[simp] theorem weight_y : weight (0, 1) = 0 := by decide

theorem twice_weight (m : ℤ × ℤ) :
    2 * weight m = m.1 * m.2 - m.1 + m.2 - ε m := by
  have h := Int.mul_emod m.1 m.2 2
  unfold weight ε
  rcases Int.emod_two_eq_zero_or_one m.1 with h₁ | h₁ <;>
    rcases Int.emod_two_eq_zero_or_one m.2 with h₂ | h₂ <;>
    simp only [h₁, h₂] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- At the origin the torus normalization cancels the carry in a full turn. -/
theorem weight_neg_fst (a m : ℤ) :
    weight (-a, m) = -((a - 1) * (m - 1) / 2) := by
  have he := twice_weight (-a, m)
  rw [ε_def] at he
  dsimp only at he
  ring_nf at he ⊢
  split at he <;> omega

/-- At infinity the opposite character contributes the degree shift m − 1
before taking the normalized inverse. -/
theorem weight_of_not_even {a m : ℤ} (h : ¬ Even (a, m)) :
    weight (a, m) = (a - 1) * (m - 1) / 2 + m - 1 := by
  have he := twice_weight (a, m)
  rw [ε_of_not_even h] at he
  dsimp only at he
  ring_nf at he ⊢
  omega

/-- The weight of a primitive character at infinity. -/
theorem weight_of_isCoprime {a m : ℤ} (h : IsCoprime a m) :
    weight (a, m) = (a - 1) * (m - 1) / 2 + m - 1 :=
  weight_of_not_even (h.not_even_prod (by decide))

@[simp] theorem weight_neg (m : ℤ × ℤ) :
    weight (-m) = weight m + m.1 - m.2 := by
  have h := twice_weight (-m)
  rw [Prod.fst_neg, Prod.snd_neg, neg_mul_neg, ε_neg] at h
  have := twice_weight m
  omega

/-- Form for multiplication in the order X then F. -/
def ordered : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinForm.linMulLin (LinearMap.snd ..) (LinearMap.fst ..)

theorem ordered_apply (m n : ℤ × ℤ) : ordered m n = m.2 * n.1 := (rfl)

/-- Negative determinant in positive coordinates. -/
def skew : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  -((Module.Basis.finTwoProd ℤ).detDualEquiv.toLinearMap)

theorem skew_apply (m n : ℤ × ℤ) : skew m n = m.2 * n.1 - n.2 * m.1 := by
  change -((Module.Basis.finTwoProd ℤ).detDualEquiv m n) = _
  rw [Module.Basis.detDualEquiv_apply, Module.Basis.det_finTwoProd_apply, neg_sub, mul_comm m.1]

/-- The alternating commutator pairing used by the normalized quantum torus. -/
theorem skew_isAlt : skew.IsAlt := by
  exact fun m ↦ neg_eq_zero.mpr ((Module.Basis.finTwoProd ℤ).detDualEquiv_self m)

section Degree

variable {v : ℤ × ℤ}

/-- The degree of a character evaluated on a ray. -/
def degree (v : ℤ × ℤ) : (ℤ × ℤ) →+ ℤ := (skew (-v.2, v.1)).toAddMonoidHom

theorem degree_apply (v g : ℤ × ℤ) : degree v g = g.1 * v.1 + g.2 * v.2 := by
  change skew _ _ = _
  rw [skew_apply]
  dsimp
  ring

@[simp] theorem degree_boundary (v : ℤ × ℤ) : degree v (-v.2, v.1) = 0 := by
  exact skew_isAlt.self_eq_zero (-v.2, v.1)

/-- A character pairing to one with the ray splits the degree map. -/
theorem degree_surjective {u : ℤ × ℤ} (hu : degree v u = 1) :
    Function.Surjective (degree v) :=
  fun i ↦ ⟨i • u, by rw [map_zsmul, hu, smul_eq_mul, mul_one]⟩

/-- The stabilizer of one grade consists precisely of the multiples of
the boundary character. -/
theorem degree_eq_zero_iff {u : ℤ × ℤ} (hu : degree v u = 1) (g : ℤ × ℤ) :
    degree v g = 0 ↔ ∃ k : ℤ, k • (-v.2, v.1) = g := by
  change -((Module.Basis.finTwoProd ℤ).detDualEquiv (-v.2, v.1) g) = 0 ↔ _
  rw [neg_eq_zero]
  apply Module.Basis.detDualEquiv_apply_eq_zero_iff (u := -u)
  rw [map_neg]
  exact hu

end Degree

/-- Integral multiplication exponent. -/
def twist (m n : ℤ × ℤ) : ℤ := ordered m n + weight m + weight n - weight (m + n)

@[simp] theorem ε_X : ε (1, 0) = 1 := by decide

@[simp] theorem ε_F : ε (0, 1) = 1 := by decide

@[simp] theorem twist_X_F : twist (1, 0) (0, 1) = -1 := by decide

@[simp] theorem twist_F_X : twist (0, 1) (1, 0) = 0 := by decide

theorem twist_def (m n : ℤ × ℤ) :
    twist m n = ordered m n + weight m + weight n - weight (m + n) := (rfl)

@[simp] theorem twist_zero (m : ℤ × ℤ) : twist m 0 = 0 := by simp [twist]

@[simp] theorem zero_twist (m : ℤ × ℤ) : twist 0 m = 0 := by simp [twist]

theorem twice_twist (m n : ℤ × ℤ) :
    2 * twist m n = skew m n - ε m - ε n + ε (m + n) := by
  rw [twist, mul_sub, mul_add, mul_add, twice_weight, twice_weight, twice_weight,
    skew_apply, ordered_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem twist_eq (m n : ℤ × ℤ) :
    twist m n = (skew m n - ε m - ε n + ε (m + n)) / 2 := by
  rw [← twice_twist]
  omega

variable {R : Type*} [CommSemiring R] (q : Rˣ)

/-- The normalized factor set over the original coefficient semiring. -/
def factor (m n : Multiplicative (ℤ × ℤ)) : Rˣ := q ^ twist m.toAdd n.toAdd

@[simp] theorem factor_apply (m n : Multiplicative (ℤ × ℤ)) :
    factor q m n = q ^ twist m.toAdd n.toAdd := (rfl)

instance : IsFactorSet (factor q) where
  cocycle a b c := by
    simp only [factor, ← zpow_add, twist, toAdd_mul, map_add, LinearMap.add_apply, add_assoc]
    congr 1
    omega
  one_left a := by
    simp

/-- The split toric q-connection algebra in a positive basis. -/
abbrev Torus := twistedMonoidAlgebra R (Multiplicative (ℤ × ℤ)) (factor q)

/-- Normalized character of weight m. -/
def Z (m : ℤ × ℤ) : Torus q := TwistedMonoidAlgebra.of (ofAdd m)

theorem Z_def (m : ℤ × ℤ) : Z q m = TwistedMonoidAlgebra.of (ofAdd m) := (rfl)

@[simp] theorem Z_zero : Z q 0 = 1 := TwistedMonoidAlgebra.of_one

/-- Normalized characters indexed by the additive lattice. -/
def basis : Module.Basis (ℤ × ℤ) R (Torus q) :=
  (TwistedMonoidAlgebra.basis R _ (factor q)).reindex Multiplicative.toAdd

@[simp] theorem basis_apply (m : ℤ × ℤ) : basis q m = Z q m := by
  simp [basis, Z]

@[simp] theorem basis_repr_Z (m : ℤ × ℤ) :
    (basis q).repr (Z q m) = Finsupp.single m 1 := by
  rw [← basis_apply, Module.Basis.repr_self]

@[simp] theorem basis_repr_one : (basis q).repr 1 = Finsupp.single 0 1 := by
  rw [← Z_zero q, basis_repr_Z]

/-- The coefficient of an additive character in the twisted monoid basis. -/
theorem basis_repr_apply (x : Torus q) (m : ℤ × ℤ) :
    (basis q).repr x m =
      (TwistedMonoidAlgebra.basis R _ (factor q)).repr x (ofAdd m) := by
  simp only [basis, Module.Basis.repr_reindex_apply, Multiplicative.toAdd_symm_eq]

@[simp] theorem Z_mul (m n : ℤ × ℤ) :
    Z q m * Z q n = ((q ^ twist m n : Rˣ) : R) • Z q (m + n) :=
  TwistedMonoidAlgebra.of_mul_of ..

/-- The commutator exponent is the negative determinant. -/
theorem twist_comm (m n : ℤ × ℤ) : twist m n = skew m n + twist n m := by
  unfold twist
  rw [add_comm n m, skew_apply, ordered_apply, ordered_apply]
  omega

theorem Z_comm (m n : ℤ × ℤ) :
    Z q m * Z q n = ((q ^ skew m n : Rˣ) : R) • (Z q n * Z q m) := by
  rw [Z_mul, Z_mul, twist_comm m n, zpow_add, Units.val_mul, mul_smul, add_comm m n]

/-- Commutation with the character det(v, −) at a boundary ray. -/
theorem Z_boundary_mul (v m : ℤ × ℤ) :
    Z q (-v.2, v.1) * Z q m =
      ((q ^ (m.1 * v.1 + m.2 * v.2) : Rˣ) : R) • (Z q m * Z q (-v.2, v.1)) := by
  rw [Z_comm, ← degree_apply]
  rfl

@[simp] theorem twist_neg (m : ℤ × ℤ) : twist m (-m) = -ε m := by
  have h := twice_twist m (-m)
  rw [ε_neg, add_neg_cancel, ε_zero, map_neg,
    skew_isAlt.self_eq_zero, neg_zero] at h
  omega

/-- Invertible normalized character with its explicit inverse. -/
def ZUnit (m : ℤ × ℤ) : (Torus q)ˣ :=
  (TwistedMonoidAlgebra.isUnit_of (α := factor q) (ofAdd m)).unit

@[simp] theorem val_ZUnit (m : ℤ × ℤ) : (ZUnit q m : Torus q) = Z q m := (rfl)

@[simp] theorem isUnit_Z (m : ℤ × ℤ) : IsUnit (Z q m) := (ZUnit q m).isUnit

@[simp] theorem val_inv_ZUnit (m : ℤ × ℤ) :
    (↑(ZUnit q m)⁻¹ : Torus q) = ((q ^ ε m : Rˣ) : R) • Z q (-m) := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [val_ZUnit, mul_smul_comm, Z_mul, twist_neg, add_neg_cancel, smul_smul, ← Units.val_mul]
  simp

/-- The inverse character in the unit group, including the parity correction. -/
theorem ZUnit_inv_eq_map_mul (m : ℤ × ℤ) :
    (ZUnit q m)⁻¹ = Units.map (algebraMap R (Torus q)) (q ^ ε m) * ZUnit q (-m) :=
  Units.ext <| by simp [Algebra.smul_def, -map_zpow]

@[simp] theorem ZUnit_zero : ZUnit q 0 = 1 :=
  Units.ext (Z_zero q)

@[simp] theorem ZUnit_mul (m n : ℤ × ℤ) :
    ZUnit q m * ZUnit q n =
      Units.map (algebraMap R (Torus q)) (q ^ twist m n) * ZUnit q (m + n) :=
  Units.ext <| by simp [Algebra.smul_def, -map_zpow]

/-- The eigenvalue of the opposite character includes the parity correction. -/
theorem apply_Z_neg_of_eigen {M : Type*} [AddCommMonoid M] [Module R M]
    {q t : Rˣ} (ρ : Torus q →ₐ[R] Module.End R M) {v : ℤ × ℤ} {x : M}
    (h : ρ (Z q v) x = (t : R) • x) :
    ρ (Z q (-v)) x = (↑(q ^ (-ε v) * t⁻¹) : R) • x := by
  have he := congrArg (fun z ↦ ρ z x) (Z_mul q (-v) (- -v))
  rw [map_mul, mul_apply_eq_comp, twist_neg, ε_neg, add_neg_cancel, Z_zero, map_smul,
    map_one, LinearMap.smul_apply, one_apply_eq_self, neg_neg, h, map_smul] at he
  rw [mul_comm, Units.val_mul, mul_smul, ← he, ← mul_smul, ← Units.val_mul,
    inv_mul_cancel, Units.val_one, one_smul]

/-- Change to the ordered monomials, without adjoining a square root. -/
def orderedEquiv : Torus q ≃ₐ[R] QuantumTorus R (ℤ × ℤ) q ordered :=
  TwistedMonoidAlgebra.equivOfCoboundary (QuantumTorus.factorSet q ordered) (factor q)
    (fun m ↦ q ^ weight m.toAdd) fun m n ↦ by
      simp only [factor, QuantumTorus.factorSet_apply, toAdd_mul, ← zpow_add, twist]
      congr 1
      omega

@[simp] theorem orderedEquiv_Z (m : ℤ × ℤ) :
    orderedEquiv q (Z q m) =
      ((q ^ weight m : Rˣ) : R) • QuantumTorus.monomial q ordered m :=
  by simp [orderedEquiv, Z, TwistedMonoidAlgebra.equivOfCoboundary_of, QuantumTorus.monomial_def]

@[simp] theorem orderedEquiv_symm_monomial (m : ℤ × ℤ) :
    (orderedEquiv q).symm (QuantumTorus.monomial q ordered m) =
      ((q ^ (-weight m) : Rˣ) : R) • Z q m := by
  apply (orderedEquiv q).injective
  simp [smul_smul, ← Units.val_mul]

/-- If q has a square root, the parity rescaling identifies the integral
factor with the factor of the negative determinant. -/
theorem square_coboundary (u : Rˣ) (hu : q = u ^ 2) (m n : Multiplicative (ℤ × ℤ)) :
    factor q m n * u ^ (-ε (m * n).toAdd) =
      QuantumTorus.factorSet u skew m n * (u ^ (-ε m.toAdd) * u ^ (-ε n.toAdd)) := by
  simp only [factor, QuantumTorus.factorSet_apply, toAdd_mul,
    show q = u ^ (2 : ℤ) by simpa using hu, ← zpow_mul, ← zpow_add, twice_twist]
  congr 1
  omega

/-- Comparison with the based torus for the negative determinant. -/
def squareEquiv (u : Rˣ) (hu : q = u ^ 2) :
    Torus q ≃ₐ[R] QuantumTorus R (ℤ × ℤ) u skew :=
  TwistedMonoidAlgebra.equivOfCoboundary (QuantumTorus.factorSet u skew) (factor q)
    (fun m ↦ u ^ (-ε m.toAdd)) (square_coboundary q u hu)

@[simp] theorem squareEquiv_Z (u : Rˣ) (hu : q = u ^ 2) (m : ℤ × ℤ) :
    squareEquiv q u hu (Z q m) =
      ((u ^ (-ε m) : Rˣ) : R) • QuantumTorus.monomial u skew m :=
  by simp [squareEquiv, Z, TwistedMonoidAlgebra.equivOfCoboundary_of, QuantumTorus.monomial_def]

@[simp] theorem squareEquiv_symm_monomial (u : Rˣ) (hu : q = u ^ 2) (m : ℤ × ℤ) :
    (squareEquiv q u hu).symm (QuantumTorus.monomial u skew m) =
      ((u ^ ε m : Rˣ) : R) • Z q m := by
  apply (squareEquiv q u hu).injective
  simp [smul_smul, ← Units.val_mul]

/-- Ring maps from the integral torus agree if they agree on scalars and characters. -/
theorem ringHom_ext {B : Type*} [Semiring B] {f g : Torus q →+* B}
    (hr : ∀ a, f (algebraMap R _ a) = g (algebraMap R _ a))
    (hz : ∀ m, f (Z q m) = g (Z q m)) : f = g := by
  exact TwistedMonoidAlgebra.ringHom_ext (factor q) hr (fun m ↦ hz m.toAdd)

variable {A : Type*} [Semiring A] [Algebra R A]

/-- An invertible coordinate and shift with multiplier q. -/
@[ext] structure Operators (A : Type*) [Semiring A] [Algebra R A] where
  /-- Multiplication by the coordinate, normalized as q times the first character. -/
  X : Aˣ
  /-- The shift operator associated to the second character. -/
  F : Aˣ
  relation : F * X = Units.map (algebraMap R A) q * X * F

namespace Operators

variable {q} (p : Operators q A)

theorem zpow_comm (i j : ℤ) :
    p.F ^ i * p.X ^ j = Units.map (algebraMap R A) (q ^ (i * j)) * p.X ^ j * p.F ^ i := by
  rw [map_zpow]
  exact Commute.zpow_mul_zpow_of_mul_eq
    (Commute.units_of_val (Algebra.commute_algebraMap_left _ _))
    (Commute.units_of_val (Algebra.commute_algebraMap_left _ _)) p.relation i j

/-- The ordered torus acts via the given coordinate and shift. -/
def orderedHom : QuantumTorus R (ℤ × ℤ) q ordered →ₐ[R] A :=
  QuantumTorus.lift q ordered (fun m ↦ ↑(p.X ^ m.1 * p.F ^ m.2)) (by simp) fun m n ↦ by
    have h : (p.X ^ m.1 * p.F ^ m.2) * (p.X ^ n.1 * p.F ^ n.2) =
        Units.map (algebraMap R A) (q ^ ordered m n) *
          (p.X ^ (m + n).1 * p.F ^ (m + n).2) := by
      have hq : Commute (Units.map (algebraMap R A) (q ^ (m.2 * n.1))) (p.X ^ m.1) :=
        Commute.units_of_val (Algebra.commute_algebraMap_left _ _)
      rw [ordered_apply, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
        mul_assoc, ← mul_assoc (p.F ^ m.2), p.zpow_comm,
        mul_assoc _ (p.X ^ n.1), mul_assoc _ (p.X ^ n.1 * _),
        ← mul_assoc (p.X ^ m.1),
        hq.symm.eq]
      simp only [mul_assoc]
    exact (congrArg Units.val h).trans (Algebra.smul_def _ _).symm

@[simp] theorem orderedHom_monomial (m : ℤ × ℤ) :
    p.orderedHom (QuantumTorus.monomial q ordered m) = ↑(p.X ^ m.1 * p.F ^ m.2) :=
  QuantumTorus.lift_monomial ..

/-- Reconstruction of the algebra action from the two operators. -/
def lift : Torus q →ₐ[R] A := p.orderedHom.comp (orderedEquiv q).toAlgHom

@[simp] theorem lift_Z (m : ℤ × ℤ) :
    p.lift (Z q m) = ((q ^ weight m : Rˣ) : R) • (↑(p.X ^ m.1 * p.F ^ m.2) : A) := by
  simp [lift, orderedEquiv_Z]

end Operators

variable {q}

/-- Read off X and F in ordered coordinates. -/
def operators (f : Torus q →ₐ[R] A) : Operators q A :=
  let g := f.comp (orderedEquiv q).symm.toAlgHom
  { X := Units.map g.toMonoidHom (QuantumTorus.monomialUnit q ordered (1, 0))
    F := Units.map g.toMonoidHom (QuantumTorus.monomialUnit q ordered (0, 1))
    relation := by
      apply Units.ext
      simp only [Units.val_mul, Units.coe_map, QuantumTorus.val_monomialUnit]
      rw [mul_assoc, ← map_mul, ← map_mul, QuantumTorus.monomial_mul_monomial,
        QuantumTorus.monomial_mul_monomial, add_comm]
      simp [ordered_apply, Algebra.smul_def] }

@[simp] theorem operators_X (f : Torus q →ₐ[R] A) :
    ((operators f).X : A) = (q : R) • f (Z q (1, 0)) := by
  simp [operators]

@[simp] theorem operators_F (f : Torus q →ₐ[R] A) :
    ((operators f).F : A) = f (Z q (0, 1)) := by
  simp [operators]

/-- Giving an algebra action (take A to be the endomorphism ring) is equivalent
to giving an invertible q-commuting pair. -/
def operatorEquiv : (Torus q →ₐ[R] A) ≃ Operators q A where
  toFun := operators
  invFun := Operators.lift
  left_inv f := by
    have h : (operators f).orderedHom = f.comp (orderedEquiv q).symm.toAlgHom := by
      apply QuantumTorus.algHom_ext_of_basis (Module.Basis.finTwoProd ℤ)
      intro i
      rw [Operators.orderedHom_monomial]
      fin_cases i
      all_goals simp [operators]
    ext a
    simp [Operators.lift, h]
  right_inv p := by
    apply Operators.ext <;> apply Units.ext <;> simp [operators, Operators.lift, smul_smul]

@[simp] theorem operatorEquiv_apply (f : Torus q →ₐ[R] A) :
    operatorEquiv f = operators f := (rfl)

@[simp] theorem operatorEquiv_symm_apply (p : Operators q A) :
    operatorEquiv.symm p = p.lift := (rfl)

@[simp] theorem operators_lift (p : Operators q A) : operators p.lift = p :=
  operatorEquiv.apply_symm_apply p

@[simp] theorem lift_operators (f : Torus q →ₐ[R] A) : (operators f).lift = f :=
  operatorEquiv.symm_apply_apply f

/-- The two coordinate characters suffice to determine an algebra action. -/
@[ext] theorem algHom_ext_of_generators {f g : Torus q →ₐ[R] A}
    (hx : f (Z q (1, 0)) = g (Z q (1, 0))) (hf : f (Z q (0, 1)) = g (Z q (0, 1))) :
    f = g := by
  apply operatorEquiv.injective
  apply Operators.ext <;> apply Units.ext <;> simp [hx, hf]

end QPainleve.IntegralTorus
