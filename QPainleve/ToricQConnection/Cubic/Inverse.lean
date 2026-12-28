/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Cubic.Basic

/-!
# The one free coefficient of a cubic with fixed norm

For invertible `k` the eight middle coefficients determine all coefficients
of the spectral cubic except the linear coefficient of `b`. This calculation
only inverts `k`, with no division by small integers.
-/

public noncomputable section

open Polynomial

namespace QPainleve.ToricQConnection.Cubic.Equation

variable {R : Type*} [CommRing R] (k : Rˣ) (N : R[X]) (t : R)

/-- Reconstruct the coefficients using the parameter `t = b₁`. -/
def reconstruct : Equation R :=
  let a₀ := -N.coeff 1
  let a₁ := -(↑k⁻¹ : R) ^ 2 * N.coeff 8
  let b₀ := N.coeff 2 + a₁
  let b₂ := (↑k⁻¹ : R) * (N.coeff 7 + (k : R) ^ 2 * a₀)
  ⟨![a₀, a₁], ![b₀, t, b₂],
    ![3 * (k : R) + t - N.coeff 3, b₂ - 2 * (k : R) * a₀ - N.coeff 4,
      (k : R) * b₀ - 2 * (k : R) * a₁ - N.coeff 5,
      3 * (k : R) ^ 2 + (k : R) * t - N.coeff 6]⟩

/-- The triangular formulas for all nine coefficients. -/
theorem reconstruct_def :
    reconstruct k N t =
    let a₀ := -N.coeff 1
    let a₁ := -(↑k⁻¹ : R) ^ 2 * N.coeff 8
    let b₀ := N.coeff 2 + a₁
    let b₂ := (↑k⁻¹ : R) * (N.coeff 7 + (k : R) ^ 2 * a₀)
    ⟨![a₀, a₁], ![b₀, t, b₂],
      ![3 * (k : R) + t - N.coeff 3, b₂ - 2 * (k : R) * a₀ - N.coeff 4,
        (k : R) * b₀ - 2 * (k : R) * a₁ - N.coeff 5,
        3 * (k : R) ^ 2 + (k : R) * t - N.coeff 6]⟩ := by rfl

@[simp] theorem reconstruct_b_one : (reconstruct k N t).b 1 = t := by rfl

/-- A norm determines the original equation once the free coefficient is fixed. -/
@[simp] theorem reconstruct_norm (P : Equation R) :
    reconstruct k (P.norm k) (P.b 1) = P := by
  have h1 : (P.norm k).coeff 1 = _ := P.coeff_norm k (1 : Fin 10)
  have h2 : (P.norm k).coeff 2 = _ := P.coeff_norm k (2 : Fin 10)
  have h3 : (P.norm k).coeff 3 = _ := P.coeff_norm k (3 : Fin 10)
  have h4 : (P.norm k).coeff 4 = _ := P.coeff_norm k (4 : Fin 10)
  have h5 : (P.norm k).coeff 5 = _ := P.coeff_norm k (5 : Fin 10)
  have h6 : (P.norm k).coeff 6 = _ := P.coeff_norm k (6 : Fin 10)
  have h7 : (P.norm k).coeff 7 = _ := P.coeff_norm k (7 : Fin 10)
  have h8 : (P.norm k).coeff 8 = _ := P.coeff_norm k (8 : Fin 10)
  simp only [normCoeffs_def, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h2 h3 h4 h5 h6 h7 h8
  have hs : (↑k⁻¹ : R) ^ 2 * (k : R) ^ 2 = 1 := by rw [← mul_pow, Units.inv_mul, one_pow]
  ext i <;> fin_cases i <;>
    simp [reconstruct_def, h1, h2, h3, h4, h5, h6, h7, h8, ← mul_assoc, hs]

/-- Every polynomial with the prescribed degree bound and outer coefficients
is obtained for every choice of the free coefficient. -/
theorem norm_reconstruct (hd : N.degree < 10) (h₀ : N.coeff 0 = 1)
    (h₉ : N.coeff 9 = (k : R) ^ 3) : (reconstruct k N t).norm k = N := by
  let n : degreeLT R 10 := ⟨N, mem_degreeLT.mpr hd⟩
  rw [norm_eq]
  change ((degreeLTEquiv R 10).symm _).val = n.val
  apply congrArg Subtype.val
  apply (degreeLTEquiv R 10).injective
  rw [LinearEquiv.apply_symm_apply]
  have hs : (k : R) ^ 2 * (↑k⁻¹ : R) ^ 2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
  ext i
  change _ = N.coeff i
  fin_cases i <;> simp [normCoeffs_def, reconstruct_def, h₀, h₉, ← mul_assoc, hs]

/-- The norm fibre is parametrized by the coefficient of `XZ`. -/
def normFiberEquiv (hd : N.degree < 10) (h₀ : N.coeff 0 = 1)
    (h₉ : N.coeff 9 = (k : R) ^ 3) : {P : Equation R // P.norm k = N} ≃ R where
  toFun P := P.val.b 1
  invFun u := ⟨reconstruct k N u, norm_reconstruct k N u hd h₀ h₉⟩
  left_inv P := by
    obtain ⟨P, rfl⟩ := P
    exact Subtype.ext (reconstruct_norm k P)
  right_inv := reconstruct_b_one k N

variable (hd : N.degree < 10) (h₀ : N.coeff 0 = 1) (h₉ : N.coeff 9 = (k : R) ^ 3)

@[simp] theorem normFiberEquiv_apply (P : {P : Equation R // P.norm k = N}) :
    normFiberEquiv k N hd h₀ h₉ P = P.val.b 1 := by rfl

@[simp] theorem normFiberEquiv_symm_apply (t : R) :
    ((normFiberEquiv k N hd h₀ h₉).symm t).val = reconstruct k N t := by rfl

end QPainleve.ToricQConnection.Cubic.Equation
