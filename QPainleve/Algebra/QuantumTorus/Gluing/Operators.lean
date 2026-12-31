/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.DirectSum.Gluing.Translation.Basic
public import QPainleve.Algebra.QuantumTorus.OperatorAction
import TauCeti.Algebra.Group.Action.Pow

/-!
# Quantum torus operators on the quotient of the integer translates

The inclusion into the next vertex twists the coordinate by the inverse of
the parameter. The resulting coordinate acts in degree `j` by `q ^ (-j)`
times its action at zero.
-/

public noncomputable section

open Multiplicative Module QPainleve.DirectSum QPainleve.DirectSum.Gluing
open QPainleve QPainleve.IntegralTorus

namespace Units

variable {R H K : Type*} [CommRing R] [AddCommGroup H] [Module R H]
    [AddCommGroup K] [Module R K] (q : Rˣ) (l r : K →ₗ[R] H)

local notation "V" => (fun _ : ℤ ↦ H)
local notation "L" => (fun _ : ℤ ↦ l)
local notation "D" => (fun _ : ℤ ↦ r)
local notation "W" => Gluing V id (· + 1) L D
local notation "ι" => vertex V id (· + 1) L D

variable (X : End R H) {Y : End R K}
    (hl : ∀ x, X (l x) = l (Y x))
    (hr : ∀ x, X (r x) = (q : R) • r (Y x))

/-- The diagonal coordinate descends to the gluing even before assuming invertibility. -/
def gluingCoordinate : End R (W) :=
  lift V id (· + 1) L D
    (fun j ↦ ((q ^ (-j) : Rˣ) : R) • (ι j).comp X) (by
      intro i x
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, id_eq, hl, hr, map_smul]
      have he : ι i (l (Y x)) = ι (i + 1) (r (Y x)) :=
        vertex_left_eq_vertex_right V id (· + 1) L D i (Y x)
      rw [he, smul_smul, ← Units.val_mul,
        ← zpow_add_one, show -(i + 1) + 1 = -i by omega])

@[simp] theorem gluingCoordinate_vertex (j : ℤ) (x : H) :
    gluingCoordinate q l r X hl hr (ι j x) = ((q ^ (-j) : Rˣ) : R) • ι j (X x) := by
  rw [gluingCoordinate, lift_vertex, LinearMap.smul_apply, LinearMap.comp_apply]

/-- Translation by one and the diagonal coordinate satisfy the quantum torus relation. -/
theorem translate_mul_gluingCoordinate :
    translate (1 : ℤ) l r 1 * gluingCoordinate q l r X hl hr =
      (q : R) • (gluingCoordinate q l r X hl hr * translate (1 : ℤ) l r 1) := by
  apply DirectSum.Gluing.hom_ext
  intro i x
  rw [mul_apply_eq_comp, gluingCoordinate_vertex, map_smul, translate_vertex,
    LinearMap.smul_apply, mul_apply_eq_comp, translate_vertex, gluingCoordinate_vertex,
    smul_smul, ← Units.val_mul, ← zpow_one_add, show 1 + -(1 + i) = -i by omega]

section

variable (U : (End R H)ˣ) {B : (End R K)ˣ}
    (hu : ∀ x, U.val (l x) = l (B.val x))
    (hv : ∀ x, U.val (r x) = (q : R) • r (B.val x))

/-- The diagonal coordinate with its explicit inverse. -/
private def gluingCoordinateUnit : (End R (W))ˣ where
  val := gluingCoordinate q l r U.val hu hv
  inv := gluingCoordinate q⁻¹ l r U.inv (by
    intro x
    change U⁻¹ • l x = l (B⁻¹ • x)
    rw [inv_smul_eq_iff]
    change l x = U.val (l (B.inv x))
    rw [hu]
    exact congrArg l (smul_inv_smul B x).symm) (by
    intro x
    change U⁻¹ • r x = q⁻¹ • r (B⁻¹ • x)
    rw [inv_smul_eq_iff]
    change r x = U.val ((↑q⁻¹ : R) • r (B.inv x))
    rw [map_smul, hv]
    change r x = q⁻¹ • q • r (B • B⁻¹ • x)
    rw [inv_smul_smul, smul_inv_smul])
  val_inv := by
    apply DirectSum.Gluing.hom_ext
    intro i x
    rw [mul_apply_eq_comp, gluingCoordinate_vertex, map_smul, gluingCoordinate_vertex,
      one_apply_eq_self, inv_zpow]
    change (q ^ (-i))⁻¹ • (q ^ (-i)) • ι i (U • U⁻¹ • x) = ι i x
    rw [inv_smul_smul, smul_inv_smul]
  inv_val := by
    apply DirectSum.Gluing.hom_ext
    intro i x
    rw [mul_apply_eq_comp, gluingCoordinate_vertex, map_smul, gluingCoordinate_vertex,
      one_apply_eq_self, inv_zpow]
    change (q ^ (-i)) • (q ^ (-i))⁻¹ • ι i (U⁻¹ • U • x) = ι i x
    rw [smul_inv_smul, inv_smul_smul]

/-- The operator pair on the quotient of all integer translates. -/
def gluingOperators : Operators q (End R (W)) where
  X := gluingCoordinateUnit q l r U hu hv
  F := translation (1 : ℤ) l r (ofAdd 1)
  relation := by
    apply Units.ext
    rw [Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc, translation_apply,
      toAdd_ofAdd, Units.coe_map, MonoidHom.coe_ofClass, ← Algebra.smul_def]
    exact translate_mul_gluingCoordinate q l r U.val hu hv

local notation "p" => gluingOperators q l r U hu hv

/-- The shift is the translation by one on the entire gluing. -/
theorem gluingOperators_F_val : (p).F.val = translate (1 : ℤ) l r 1 :=
  translation_apply _ _ _ (ofAdd 1)

/-- The first operator acts by the descended coordinate. -/
theorem gluingOperators_X_val : (p).X.val = gluingCoordinate q l r U.val hu hv := by rfl

@[simp] theorem gluingOperators_F_vertex (i : ℤ) (x : H) :
    (p).F.val (ι i x) = ι (i + 1) x := by
  rw [gluingOperators_F_val, translate_vertex, add_comm]

@[simp] theorem gluingOperators_X_vertex (i : ℤ) (x : H) :
    (p).X.val (ι i x) = ((q ^ (-i) : Rˣ) : R) • ι i (U.val x) :=
  gluingCoordinate_vertex q l r U.val hu hv i x

/-- Integer powers of the coordinate act on each vertex by the corresponding twisted power. -/
@[simp] theorem gluingOperators_X_zpow_vertex (j i : ℤ) (x : H) :
    ((p).X ^ j).val (ι i x) = (((q ^ (-i)) ^ j : Rˣ) : R) • ι i ((U ^ j).val x) := by
  have hc : Commute (Units.map (algebraMap R (End R H)) (q ^ (-i))) U :=
    Commute.units_of_val (Algebra.commute_algebraMap_left _ _)
  have h := TauCeti.apply_zpow_smul (f := ι i)
    (a := Units.map (algebraMap R (End R H)) (q ^ (-i)) * U) (b := (p).X)
    (fun y ↦ by
      change ι i ((↑(q ^ (-i)) : R) • U.val y) = (p).X.val (ι i y)
      rw [map_smul, gluingOperators_X_vertex]) j x
  rw [hc.mul_zpow, ← map_zpow] at h
  change ι i ((↑((q ^ (-i)) ^ j) : R) • (U ^ j).val x) = _ at h
  rw [map_smul] at h
  exact h.symm

/-- Every integer power of the shift translates by its exponent. -/
theorem gluingOperators_F_zpow_val (j : ℤ) :
    ((p).F ^ j).val = translate (1 : ℤ) l r j := by
  change (translation (1 : ℤ) l r (ofAdd 1) ^ j).val = _
  rw [← map_zpow, translation_apply, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul, mul_one, Int.cast_id]

@[simp] theorem gluingOperators_F_zpow_vertex (j i : ℤ) (x : H) :
    ((p).F ^ j).val (ι i x) = ι (i + j) x := by
  rw [gluingOperators_F_zpow_val, translate_vertex, add_comm]

end

end Units
