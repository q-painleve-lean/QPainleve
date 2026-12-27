/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.QuantumTorus.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Integral twist of the plane quantum torus

In positive coordinates on the character lattice, the parity correction makes the
alternating half-determinant twist integral. Two changes of basis identify this
algebra with the ordered torus and, given a square root, the alternating torus.
-/

public noncomputable section

open TauCeti Multiplicative

namespace QPainleve.IntegralTorus

/-- The parity correction, zero precisely on twice the lattice. -/
@[expose] def ε (m : ℤ × ℤ) : ℤ := if m.1 % 2 = 0 ∧ m.2 % 2 = 0 then 0 else 1

/-- Power of the multiplier in the ordered expression for a normalized monomial. -/
@[expose] def weight (m : ℤ × ℤ) : ℤ := (m.1 * m.2 - m.1 + m.2 - ε m) / 2

theorem twice_weight (m : ℤ × ℤ) :
    2 * weight m = m.1 * m.2 - m.1 + m.2 - ε m := by
  have h := Int.mul_emod m.1 m.2 2
  unfold weight ε
  rcases show m.1 % 2 = 0 ∨ m.1 % 2 = 1 by omega with h₁ | h₁ <;>
    rcases show m.2 % 2 = 0 ∨ m.2 % 2 = 1 by omega with h₂ | h₂ <;>
    simp only [h₁, h₂] at h ⊢ <;> norm_num at h ⊢ <;> omega

/-- Form for multiplication in the order X then F. -/
def ordered : LinearMap.BilinForm ℤ (ℤ × ℤ) :=
  LinearMap.BilinForm.comp (LinearMap.mul ℤ ℤ) (LinearMap.snd ..) (LinearMap.fst ..)

theorem ordered_apply (m n : ℤ × ℤ) : ordered m n = m.2 * n.1 := (rfl)

/-- Negative determinant in positive coordinates. -/
def skew : LinearMap.BilinForm ℤ (ℤ × ℤ) := ordered - ordered.flip

theorem skew_apply (m n : ℤ × ℤ) : skew m n = m.2 * n.1 - n.2 * m.1 := (rfl)

/-- Integral multiplication exponent. -/
@[expose] def twist (m n : ℤ × ℤ) : ℤ := ordered m n + weight m + weight n - weight (m + n)

theorem twice_twist (m n : ℤ × ℤ) :
    2 * twist m n = skew m n - ε m - ε n + ε (m + n) := by
  rw [twist, mul_sub, mul_add, mul_add, twice_weight, twice_weight, twice_weight,
    skew_apply, ordered_apply, Prod.fst_add, Prod.snd_add]
  ring

theorem twist_eq (m n : ℤ × ℤ) :
    twist m n = (skew m n - ε m - ε n + ε (m + n)) / 2 := by
  rw [← twice_twist]
  omega

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The normalized factor set over the original coefficient ring. -/
def factor (m n : Multiplicative (ℤ × ℤ)) : Rˣ := q ^ twist m.toAdd n.toAdd

instance : IsFactorSet (factor q) where
  cocycle a b c := by
    simp only [factor, ← zpow_add, twist, toAdd_mul, map_add, LinearMap.add_apply, add_assoc]
    congr 1
    omega
  one_left a := by
    have h : weight 0 = 0 := by decide
    simp [factor, twist, h]

/-- The split toric q-connection algebra in a positive basis. -/
abbrev Torus := twistedMonoidAlgebra R (Multiplicative (ℤ × ℤ)) (factor q)

/-- Normalized character of weight m. -/
def Z (m : ℤ × ℤ) : Torus q := TwistedMonoidAlgebra.of (ofAdd m)

@[simp] theorem Z_zero : Z q 0 = 1 := TwistedMonoidAlgebra.of_one

/-- Normalized characters indexed by the additive lattice. -/
def basis : Module.Basis (ℤ × ℤ) R (Torus q) :=
  (TwistedMonoidAlgebra.basis R _ (factor q)).reindex Multiplicative.toAdd

@[simp] theorem basis_apply (m : ℤ × ℤ) : basis q m = Z q m := by
  simp [basis, Z]

theorem Z_mul (m n : ℤ × ℤ) :
    Z q m * Z q n = ((q ^ twist m n : Rˣ) : R) • Z q (m + n) :=
  TwistedMonoidAlgebra.of_mul_of ..

theorem Z_comm (m n : ℤ × ℤ) :
    Z q m * Z q n = ((q ^ skew m n : Rˣ) : R) • (Z q n * Z q m) := by
  have h : twist m n = skew m n + twist n m := by
    unfold twist
    rw [add_comm n m, skew_apply, ordered_apply, ordered_apply]
    omega
  rw [Z_mul, Z_mul, h, zpow_add, Units.val_mul, mul_smul, add_comm m n]

/-- Commutation with the character det(v, −) at a boundary ray. -/
theorem Z_boundary_mul (v m : ℤ × ℤ) :
    Z q (-v.2, v.1) * Z q m =
      ((q ^ (m.1 * v.1 + m.2 * v.2) : Rˣ) : R) • (Z q m * Z q (-v.2, v.1)) := by
  rw [Z_comm, skew_apply]
  simp [mul_comm, sub_eq_add_neg]

private theorem twist_neg (m : ℤ × ℤ) : twist m (-m) = -ε m := by
  have he : ε (-m) = ε m := by
    simp only [ε, Prod.fst_neg, Prod.snd_neg]
    split_ifs <;> omega
  have h := twice_twist m (-m)
  rw [he, add_neg_cancel, show ε 0 = 0 by decide, skew_apply, Prod.fst_neg,
    Prod.snd_neg, neg_mul, mul_neg, sub_self] at h
  omega

/-- Invertible normalized character with its explicit inverse. -/
def ZUnit (m : ℤ × ℤ) : (Torus q)ˣ where
  val := Z q m
  inv := ((q ^ ε m : Rˣ) : R) • Z q (-m)
  val_inv := by
    rw [mul_smul_comm, Z_mul, twist_neg, add_neg_cancel, smul_smul, ← Units.val_mul]
    simp
  inv_val := by
    rw [smul_mul_assoc, Z_comm, skew_apply, Prod.fst_neg, Prod.snd_neg, neg_mul, mul_neg,
      sub_self, zpow_zero, Units.val_one, one_smul, Z_mul, twist_neg, add_neg_cancel,
      smul_smul, ← Units.val_mul]
    simp

@[simp] theorem val_ZUnit (m : ℤ × ℤ) : (ZUnit q m : Torus q) = Z q m := (rfl)

theorem val_inv_ZUnit (m : ℤ × ℤ) :
    (↑(ZUnit q m)⁻¹ : Torus q) = ((q ^ ε m : Rˣ) : R) • Z q (-m) := (rfl)

/-- Change to the ordered monomials, without adjoining a square root. -/
def orderedEquiv : Torus q ≃ₐ[R] QuantumTorus R (ℤ × ℤ) q ordered :=
  TwistedMonoidAlgebra.equivOfCoboundary (QuantumTorus.factorSet q ordered) (factor q)
    (fun m ↦ q ^ weight m.toAdd) fun m n ↦ by
      simp only [factor, QuantumTorus.factorSet_apply, toAdd_mul, ← zpow_add, twist]
      congr 1
      omega

theorem orderedEquiv_Z (m : ℤ × ℤ) :
    orderedEquiv q (Z q m) =
      ((q ^ weight m : Rˣ) : R) • QuantumTorus.monomial q ordered m :=
  by simp [orderedEquiv, Z, TwistedMonoidAlgebra.equivOfCoboundary_of, QuantumTorus.monomial_def]

/-- Comparison with the based torus for the negative determinant. -/
def squareEquiv (u : Rˣ) (hu : q = u ^ 2) :
    Torus q ≃ₐ[R] QuantumTorus R (ℤ × ℤ) u skew :=
  TwistedMonoidAlgebra.equivOfCoboundary (QuantumTorus.factorSet u skew) (factor q)
    (fun m ↦ u ^ (-ε m.toAdd)) fun m n ↦ by
      simp only [factor, QuantumTorus.factorSet_apply, toAdd_mul,
        show q = u ^ (2 : ℤ) by simpa using hu,
        ← zpow_mul, ← zpow_add, twice_twist]
      congr 1
      omega

theorem squareEquiv_Z (u : Rˣ) (hu : q = u ^ 2) (m : ℤ × ℤ) :
    squareEquiv q u hu (Z q m) =
      ((u ^ (-ε m) : Rˣ) : R) • QuantumTorus.monomial u skew m :=
  by simp [squareEquiv, Z, TwistedMonoidAlgebra.equivOfCoboundary_of, QuantumTorus.monomial_def]

variable {A : Type*} [Ring A] [Algebra R A]

/-- An invertible coordinate and shift with multiplier q. -/
@[ext] structure Operators (A : Type*) [Ring A] [Algebra R A] where
  /-- Multiplication by the coordinate, normalized as q times the first character. -/
  X : Aˣ
  /-- The shift operator associated to the second character. -/
  F : Aˣ
  relation : F * X = Units.map (algebraMap R A) q * X * F

namespace Operators

variable {q} (p : Operators q A)

private theorem central (a : Rˣ) (b : Aˣ) :
    Commute (Units.map (algebraMap R A) a) b :=
  Units.ext (Algebra.commutes (a : R) (b : A))

theorem zpow_comm (i j : ℤ) :
    p.F ^ i * p.X ^ j = Units.map (algebraMap R A) (q ^ (i * j)) * p.X ^ j * p.F ^ i := by
  let c : Aˣ := Units.map (algebraMap R A) q
  have h : SemiconjBy p.F p.X (c * p.X) := p.relation
  have hj := (h.zpow_right j).eq
  rw [(central q p.X).mul_zpow] at hj
  have h' : SemiconjBy (p.X ^ j) p.F ((c ^ j)⁻¹ * p.F) := by
    rw [SemiconjBy, mul_assoc, hj, ← mul_assoc, inv_mul_cancel_left]
  have hi := (h'.zpow_right i).eq
  rw [((central q p.F).zpow_left j).inv_left.mul_zpow, inv_zpow, mul_assoc] at hi
  rw [map_zpow, mul_comm i j, zpow_mul, mul_assoc, hi, mul_inv_cancel_left]

/-- The ordered torus acts via the given coordinate and shift. -/
def orderedHom : QuantumTorus R (ℤ × ℤ) q ordered →ₐ[R] A :=
  QuantumTorus.lift q ordered (fun m ↦ ↑(p.X ^ m.1 * p.F ^ m.2)) (by simp) fun m n ↦ by
    have h : (p.X ^ m.1 * p.F ^ m.2) * (p.X ^ n.1 * p.F ^ n.2) =
        Units.map (algebraMap R A) (q ^ ordered m n) *
          (p.X ^ (m + n).1 * p.F ^ (m + n).2) := by
      rw [ordered_apply, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
        mul_assoc, ← mul_assoc (p.F ^ m.2), p.zpow_comm,
        mul_assoc _ (p.X ^ n.1), mul_assoc _ (p.X ^ n.1 * _),
        ← mul_assoc (p.X ^ m.1), (central _ _).symm.eq]
      simp only [mul_assoc]
    exact (congrArg Units.val h).trans (Algebra.smul_def _ _).symm

@[simp] theorem orderedHom_monomial (m : ℤ × ℤ) :
    p.orderedHom (QuantumTorus.monomial q ordered m) = ↑(p.X ^ m.1 * p.F ^ m.2) :=
  QuantumTorus.lift_monomial ..

/-- Reconstruction of the algebra action from the two operators. -/
def lift : Torus q →ₐ[R] A := p.orderedHom.comp (orderedEquiv q).toAlgHom

theorem lift_Z (m : ℤ × ℤ) :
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

theorem operators_X (f : Torus q →ₐ[R] A) :
    ((operators f).X : A) = (q : R) • f (Z q (1, 0)) := by
  simp only [operators, Units.coe_map, QuantumTorus.val_monomialUnit]
  change f ((orderedEquiv q).symm _) = _
  rw [← map_smul]
  congr 1
  apply (orderedEquiv q).injective
  rw [AlgEquiv.apply_symm_apply, map_smul, orderedEquiv_Z, show weight (1, 0) = -1 by decide,
    smul_smul]
  simp

theorem operators_F (f : Torus q →ₐ[R] A) :
    ((operators f).F : A) = f (Z q (0, 1)) := by
  simp only [operators, Units.coe_map, QuantumTorus.val_monomialUnit]
  change f ((orderedEquiv q).symm _) = _
  congr 1
  apply (orderedEquiv q).injective
  rw [AlgEquiv.apply_symm_apply, orderedEquiv_Z, show weight (0, 1) = 0 by decide]
  simp

/-- Giving an algebra action (take A to be the endomorphism ring) is equivalent
to giving an invertible q-commuting pair. -/
@[expose] def operatorEquiv : (Torus q →ₐ[R] A) ≃ Operators q A where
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
    have hx : (operators p.lift).X = p.X := by
      apply Units.ext
      rw [operators_X, Operators.lift_Z, show weight (1, 0) = -1 by decide, smul_smul]
      simp
    have hf : (operators p.lift).F = p.F := by
      apply Units.ext
      rw [operators_F, Operators.lift_Z, show weight (0, 1) = 0 by decide]
      simp
    exact Operators.ext hx hf

end QPainleve.IntegralTorus
