/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.DualNumber.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.DualNumber

/-!
# Tangent directions for independent changes of matrix frames

Along a coefficient map `f : R → S`, regular frames act on either side of an
invertible matrix over `S`. We test membership of an actual dual-number lift
`A(1 − εF)` in the framed double orbit. The answer is the sum of the regular
endomorphisms and their conjugates by `A⁻¹`.
-/

public noncomputable section

open TauCeti

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*}

section Frame

variable [CommSemiring K] [Semiring R] [Semiring S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S)

/-- The regular infinitesimal changes of the right frame. -/
def regularDirections (n : Type*) : Submodule K (Matrix n n S) :=
  f.toLinearMap.mapMatrix.range

/-- A regular variation lifts entrywise over the source ring. -/
theorem mem_regularDirections_iff (M : Matrix n n S) :
    M ∈ regularDirections f n ↔ ∃ V : Matrix n n R, V.map f = M := Iff.rfl

variable [Fintype n] [DecidableEq n] (A : GL n S)

/-- Left and right infinitesimal frame changes, in the coordinates of the right frame. -/
def doubleOrbitTangent : Submodule K (Matrix n n S) :=
  regularDirections f n ⊔ (regularDirections f n).map
    (LinearMap.mulLeftRight K ((↑(A⁻¹) : Matrix n n S), ↑A))

/-- The two frame variations add in right-frame coordinates. -/
theorem mem_doubleOrbitTangent_iff (F : Matrix n n S) :
    F ∈ doubleOrbitTangent f A ↔ ∃ U V : Matrix n n R,
      F = f.mapMatrix V + (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) := by
  rw [doubleOrbitTangent, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨V, rfl⟩, _, ⟨_, ⟨U, rfl⟩, rfl⟩, rfl⟩
    exact ⟨U, V, rfl⟩
  · rintro ⟨U, V, rfl⟩
    exact ⟨_, ⟨V, rfl⟩, _, ⟨_, ⟨U, rfl⟩, rfl⟩, rfl⟩

end Frame

variable [CommRing K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[K] S) (A : GL n S)

private theorem map_firstOrderMatrix_one (U : Matrix n n R) :
    f.dualNumberMap.mapMatrix (firstOrderMatrix 1 U : Matrix n n (DualNumber R)) =
      dualNumberMatrix 1 (f.mapMatrix U) := by
  rw [coe_firstOrderMatrix, Units.val_one, mul_one]
  ext i j <;> by_cases hij : i = j <;> simp [AlgHom.mapMatrix_apply, hij]

private theorem framed_eq_iff (F : Matrix n n S) (U V : Matrix n n R) :
    dualNumberMatrix A (-(A : Matrix n n S) * F) =
      f.dualNumberMap.mapMatrix (firstOrderMatrix 1 U : Matrix n n (DualNumber R)) *
        dualNumberMatrix A 0 *
        f.dualNumberMap.mapMatrix (firstOrderMatrix 1 V : Matrix n n (DualNumber R)) ↔
      -F = f.mapMatrix V + (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) := by
  rw [map_firstOrderMatrix_one, map_firstOrderMatrix_one, dualNumberMatrix_mul,
    dualNumberMatrix_mul, one_mul, mul_one, mul_zero, zero_add, mul_one]
  have he (B C : Matrix n n S) : dualNumberMatrix A B = dualNumberMatrix A C ↔ B = C := by
    refine ⟨fun h ↦ ?_, congrArg _⟩
    ext i j
    simpa using congrArg TrivSqZeroExt.snd (congrFun₂ h i j)
  rw [he, neg_mul, ← mul_neg, eq_comm, ← Units.inv_mul_eq_iff_eq_mul, mul_add,
    Units.inv_mul_cancel_left, ← mul_assoc, eq_comm]

/-- A dual-number perturbation admits two independent regular frame changes
reducing to the identity exactly when its negative right logarithmic variation
belongs to the double-orbit tangent space. -/
theorem exists_framed_lift_iff (F : Matrix n n S) :
    (∃ U V : GL n (DualNumber R), U ∈ glDualNumberKernel n R ∧ V ∈ glDualNumberKernel n R ∧
      dualNumberMatrix A (-(A : Matrix n n S) * F) =
        f.dualNumberMap.mapMatrix (U : Matrix n n (DualNumber R)) * dualNumberMatrix A 0 *
          f.dualNumberMap.mapMatrix (V : Matrix n n (DualNumber R))) ↔
    F ∈ doubleOrbitTangent f A := by
  rw [← Submodule.neg_mem_iff, mem_doubleOrbitTangent_iff]
  simp only [mem_glDualNumberKernel_iff]
  constructor
  · rintro ⟨_, _, ⟨U, rfl⟩, ⟨V, rfl⟩, h⟩
    exact ⟨U, V, (framed_eq_iff f A F U V).mp h⟩
  · rintro ⟨U, V, h⟩
    exact ⟨_, _, ⟨U, rfl⟩, ⟨V, rfl⟩, (framed_eq_iff f A F U V).mpr h⟩

end Matrix.GeneralLinearGroup
