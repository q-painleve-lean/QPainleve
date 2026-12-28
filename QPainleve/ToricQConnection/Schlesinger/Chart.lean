/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Interpolation.SimplePole.Node
public import QPainleve.LinearAlgebra.Interpolation.SimplePole.RankTwo

/-!
# Horizontal change of common frame

Write `z i = q * ζ i` for the moving nodes. The matrix of the interpolating
frame is `P(x)/x`, with `P(x) = x I - D`. The polynomial horizontal
equation is `P(qx) A' = q A P(x)`. At a node it forces a pole condition
on the new matrix. On the old side the condition follows directly from
the image of the old matrix, even if nodes coincide.
-/

public noncomputable section

open Matrix
open scoped Matrix

namespace QPainleve.ToricQConnection.Schlesinger

open SimplePole

variable {R I : Type*} [CommRing R] [Fintype I] [DecidableEq I]
    {C : Matrix I I R} (z : I → R) (hC : IsUnit C.det)
    (q x : Rˣ) (A B : Matrix I I R)

/-- Dehomogenizing the interpolating frame away from zero. -/
theorem smul_frame :
    (x : R) • pencil C z 1 ((x⁻¹ : Rˣ) : R) = pencil C z (x : R) 1 := by
  rw [pencil_one, smul_sub, smul_smul, Units.mul_inv, pencil, one_smul]

include hC

/-- Away from the nodes the frame is invertible. -/
theorem isUnit_frame (h : ∀ i, IsUnit ((x : R) - z i)) :
    IsUnit (pencil C z 1 ((x⁻¹ : Rˣ) : R)) := by
  apply (isUnit_pencil_iff z _ _ hC).mpr
  intro i
  simpa only [mul_sub, Units.inv_mul] using (x⁻¹ : Rˣ).isUnit.mul (h i)

/-- The rational horizontal equation is equivalent on its domain to the
cleared equation. The latter can be imposed even at the poles. -/
theorem horizontal_iff (hx : ∀ i, IsUnit ((x : R) - z i))
    (hqx : ∀ i, IsUnit (((q * x : Rˣ) : R) - z i)) :
    B * (pencil C z 1 ((x⁻¹ : Rˣ) : R))⁻¹ =
      (pencil C z 1 (((q * x)⁻¹ : Rˣ) : R))⁻¹ * A ↔
    pencil C z ((q * x : Rˣ) : R) 1 * B = (q : R) • (A * pencil C z (x : R) 1) := by
  have hu := isUnit_frame z hC x hx
  have hv := isUnit_frame z hC (q * x) hqx
  rw [← hu.mul_left_inj, Matrix.nonsing_inv_mul_cancel_right _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    Matrix.mul_assoc, ← hv.mul_right_inj, Matrix.mul_nonsing_inv_cancel_left _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp hv),
    ← smul_frame, ← smul_frame, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    ← Units.val_mul, (q * x).isUnit.smul_left_cancel]

/-- At the new node the shifted equation kills the adjugate on the right.
Only separation of the once more shifted point from the nodes is needed. -/
theorem mul_adjugate_eq_zero (r : R) (i : I) (h : ∀ j, IsUnit (r * z i - z j))
    (he : pencil C z (r * z i) 1 * B = r • (A * pencil C z (z i) 1)) :
    B * (pencil C z (z i) 1).adjugate = 0 := by
  have hu := (isUnit_pencil_iff z (r * z i) 1 hC).mpr (by simpa using h)
  apply hu.mul_right_inj.mp
  rw [← Matrix.mul_assoc, he, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_adjugate,
    det_pencil z _ _ hC, Finset.prod_eq_zero (Finset.mem_univ i) (by simp)]
  simp

section RankTwo

variable {E : Matrix (Fin 2) (Fin 2) R} (a : Fin 2 → R) (hE : IsUnit E.det)
    (r : R) (M N : R → Matrix (Fin 2) (Fin 2) R)

include hE in
omit hC in
/-- The two pole conditions in the rank-two coordinates. Here `M` and `N` are
the old and new equations, and `a i = r * ζ`. It suffices to know the old
incidence at `ζ` and the cleared horizontal equation at `a i`. -/
theorem pole_conditions (i : Fin 2) (ζ : R) (ha : a i = r * ζ)
    (hM : LinearMap.range (M ζ).mulVecLin ≤ rowKernel E i)
    (h : ∀ j, IsUnit (r * a i - a j))
    (he : pencil E a (r * a i) 1 * N (a i) = r • (M (a i) * pencil E a (a i) 1)) :
    let T := (r * ζ) • (1 : Matrix (Fin 2) (Fin 2) R) +
      nodeMatrix E a - (nodeMatrix E a).trace • 1
    T * M ζ = 0 ∧ N (r * ζ) * T = 0 := by
  dsimp only
  rw [← ha, ← adjugate_pencil_fin_two]
  exact ⟨adjugate_pencil_mul_eq_zero a hE i hM,
    mul_adjugate_eq_zero a hE _ _ r i h he⟩

end RankTwo

end QPainleve.ToricQConnection.Schlesinger
