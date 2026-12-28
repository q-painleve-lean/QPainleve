/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Pencil

/-!
# Interpolation at a torus point

The ordinate in the monic cubic model is obtained from the two
invertible coordinates of the point. In particular it may vanish.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic

variable {R : Type*}

section Ring

variable [Ring R] (k : R) (x y : Rˣ)

/-- The coordinate `Z = (y⁻¹ - η₀(x)) / x` on the monic model. -/
def ordinate : R := ((↑y⁻¹ : R) - (offset k).eval (x : R)) * (↑x⁻¹ : R)

theorem ordinate_def :
    ordinate k x y = ((↑y⁻¹ : R) - (offset k).eval (x : R)) * (↑x⁻¹ : R) := by rfl

end Ring

variable [CommRing R] (k : R) (x y : Rˣ) in
@[simp] theorem mul_ordinate_add :
    (x : R) * ordinate k x y + (1 + k * (x : R) ^ 3) = (↑y⁻¹ : R) := by
  rw [← eval_offset, ordinate_def, mul_comm, mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

namespace Equation

variable [CommRing R] (k : Rˣ) (N : R[X]) (x y : Rˣ)

/-- The member through the chosen point. The coefficient of `XZ` cancels
the evaluation of the member with that coefficient zero. -/
def through : Equation R :=
  reconstruct k N (-((reconstruct k N 0).value x (ordinate k x y)) * y)

theorem through_def :
    through k N x y =
      reconstruct k N (-((reconstruct k N 0).value x (ordinate k x y)) * y) := by rfl

@[simp] theorem through_b_one :
    (through k N x y).b 1 = -((reconstruct k N 0).value x (ordinate k x y)) * y := by
  rw [through_def, reconstruct_b_one]

@[simp] theorem value_through :
    (through k N x y).value x (ordinate k x y) = 0 := by
  rw [through_def, value_reconstruct, eval_offset, mul_ordinate_add, mul_assoc,
    Units.mul_inv, mul_one, add_neg_cancel]

/-- The selected equation has the requested norm whenever its degree
and two outer coefficients are compatible. -/
theorem norm_through (hd : N.degree < 10) (h₀ : N.coeff 0 = 1)
    (h₉ : N.coeff 9 = (k : R) ^ 3) : (through k N x y).norm k = N := by
  rw [through_def, norm_reconstruct k N _ hd h₀ h₉]

/-- A cubic through a torus point is determined by its norm. -/
theorem eq_through {P : Equation R} (hN : P.norm k = N)
    (hP : P.value x (ordinate k x y) = 0) : P = through k N x y := by
  subst N
  have hd := P.degree_norm_lt k
  have h₀ := P.coeff_zero_norm k
  have h₉ := P.coeff_nine_norm k
  have hi := (injective_value_iff k (P.norm k) x (ordinate k x y) hd h₀ h₉).mpr
    (by rw [eval_offset, mul_ordinate_add]; exact (Units.isUnit y⁻¹).isRegular)
  exact congrArg Subtype.val (hi (a₁ := ⟨P, rfl⟩)
    (a₂ := ⟨_, norm_through k _ x y hd h₀ h₉⟩) (hP.trans (value_through ..).symm))

/-- The endpoint constraints on the norm are necessary and sufficient
for unique interpolation, even at a multiple norm root. -/
theorem existsUnique_through_iff :
    (∃! P : Equation R, P.norm k = N ∧ P.value x (ordinate k x y) = 0) ↔
      N.degree < 10 ∧ N.coeff 0 = 1 ∧ N.coeff 9 = (k : R) ^ 3 := by
  constructor
  · rintro ⟨P, ⟨rfl, _⟩, _⟩
    exact ⟨P.degree_norm_lt k, P.coeff_zero_norm k, P.coeff_nine_norm k⟩
  · rintro ⟨hd, h₀, h₉⟩
    exact ⟨through k N x y, ⟨norm_through k N x y hd h₀ h₉, value_through ..⟩,
      fun _ h ↦ eq_through k N x y h.1 h.2⟩

end Equation

end QPainleve.ToricQConnection.Cubic
