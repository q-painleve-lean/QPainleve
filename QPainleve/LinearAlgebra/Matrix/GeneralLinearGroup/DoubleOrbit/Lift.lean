/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.DoubleOrbit.Tangent
public import QPainleve.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# Testing double-orbit membership over dual numbers
-/

public section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*} [CommSemiring K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[K] S) (A : GL n S)

/-- For prescribed left and right infinitesimal frames, equality of the lifted
matrices is equivalent to the corresponding signed variation formula. -/
theorem framed_eq_iff (F : Matrix n n S) (U V : Matrix n n R) :
    dualNumberMatrix A (-(A : Matrix n n S) * F) =
      f.dualNumberMap.mapMatrix (firstOrderMatrix 1 U : Matrix n n (DualNumber R)) *
        dualNumberMatrix A 0 *
        f.dualNumberMap.mapMatrix (firstOrderMatrix 1 V : Matrix n n (DualNumber R)) ↔
      -F = f.mapMatrix V + (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) := by
  rw [coe_firstOrderMatrix, coe_firstOrderMatrix, Units.val_one, mul_one, mul_one,
    AlgHom.mapMatrix_apply, AlgHom.mapMatrix_apply,
    mapMatrix_dualNumberMatrix, mapMatrix_dualNumberMatrix, ← AlgHom.mapMatrix_apply,
    ← AlgHom.mapMatrix_apply, map_one, dualNumberMatrix_mul,
    dualNumberMatrix_mul, one_mul, mul_one, mul_zero, zero_add, mul_one,
    dualNumberMatrix_eq_iff, and_iff_right rfl, neg_mul, ← mul_neg, eq_comm,
    ← Units.inv_mul_eq_iff_eq_mul, mul_add,
    Units.inv_mul_cancel_left, ← mul_assoc, eq_comm]
  rfl

/-- A dual-number perturbation admits two independent regular frame changes
reducing to the identity exactly when its negative right logarithmic variation
belongs to the double-orbit tangent space. -/
theorem exists_framed_lift_iff (F : Matrix n n S) :
    (∃ U V : GL n (DualNumber R), U ∈ glDualNumberKernel n R ∧ V ∈ glDualNumberKernel n R ∧
      dualNumberMatrix A (-(A : Matrix n n S) * F) =
        f.dualNumberMap.mapMatrix (U : Matrix n n (DualNumber R)) * dualNumberMatrix A 0 *
          f.dualNumberMap.mapMatrix (V : Matrix n n (DualNumber R))) ↔
    F ∈ doubleOrbitTangent f A := by
  rw [mem_doubleOrbitTangent_iff]
  simp only [mem_glDualNumberKernel_iff]
  constructor
  · rintro ⟨_, _, ⟨U, rfl⟩, ⟨V, rfl⟩, h⟩
    refine ⟨-U, -V, ?_⟩
    rw [map_neg, map_neg, mul_neg, neg_mul, ← neg_add, ← (framed_eq_iff f A F U V).mp h, neg_neg]
  · rintro ⟨U, V, h⟩
    refine ⟨_, _, ⟨-U, rfl⟩, ⟨-V, rfl⟩, (framed_eq_iff f A F (-U) (-V)).mpr ?_⟩
    rw [map_neg, map_neg, mul_neg, neg_mul, ← neg_add, h]

end Matrix.GeneralLinearGroup
