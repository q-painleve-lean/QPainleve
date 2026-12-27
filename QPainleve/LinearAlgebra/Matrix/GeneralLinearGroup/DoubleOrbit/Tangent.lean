/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.Quotient.Subquotient
import TauCeti.LinearAlgebra.Submodule.Quotient
import Mathlib.Algebra.Ring.Action.ConjAct

/-!
# Tangent directions for independent changes of matrix frames

Along a coefficient map `f : R → S`, regular frames act on either side of an
invertible matrix over `S`. We take the sum of regular endomorphisms and their
conjugates by `A⁻¹`, then quotient out the variations of the right frame.
-/

public noncomputable section

open scoped Matrix

namespace Matrix.GeneralLinearGroup

variable {K R S n : Type*}

section Frame

variable [CommSemiring K] [Semiring R] [Semiring S] [Algebra K R] [Algebra K S]
    (f : R →ₐ[K] S)

/-- The regular infinitesimal changes of the right frame. -/
def regularDirections (n : Type*) : Submodule K (Matrix n n S) :=
  f.toLinearMap.mapMatrix.range

/-- Rewrite the submodule of regular variations as the range of the entrywise map. -/
theorem regularDirections_def (n : Type*) :
    regularDirections f n = f.toLinearMap.mapMatrix.range := by rfl

/-- A regular variation lifts entrywise over the source ring. -/
theorem mem_regularDirections_iff (M : Matrix n n S) :
    M ∈ regularDirections f n ↔ ∃ V : Matrix n n R, V.map f = M := Iff.rfl

variable [Fintype n] [DecidableEq n] (A : GL n S)

/-- Infinitesimal change of the left frame, written in the right frame. -/
def leftFrameMap : Matrix n n R →ₗ[K] Matrix n n S :=
  (LinearMap.mulLeftRight K (↑(A⁻¹), ↑A)).comp f.mapMatrix.toLinearMap

@[simp] theorem leftFrameMap_apply (U : Matrix n n R) :
    leftFrameMap f A U = (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) := by rfl

/-- Left and right infinitesimal changes of frame in right-frame coordinates. -/
def doubleOrbitTangent : Submodule K (Matrix n n S) :=
  regularDirections f n ⊔ (leftFrameMap f A).range

/-- Decompose the tangent space as the sum of right- and left-frame directions. -/
theorem doubleOrbitTangent_def :
    doubleOrbitTangent f A = regularDirections f n ⊔ (leftFrameMap f A).range := by rfl

/-- The right-frame changes are admissible variations of the double orbit. -/
theorem regularDirections_le_doubleOrbitTangent :
    regularDirections f n ≤ doubleOrbitTangent f A := le_sup_left

/-- Every infinitesimal left frame gives an admissible tangent representative. -/
theorem leftFrameMap_mem_doubleOrbitTangent (U : Matrix n n R) :
    leftFrameMap f A U ∈ doubleOrbitTangent f A :=
  Submodule.mem_sup_right ⟨U, rfl⟩

/-- The two frame variations add in right-frame coordinates. -/
theorem mem_doubleOrbitTangent_iff (F : Matrix n n S) :
    F ∈ doubleOrbitTangent f A ↔ ∃ U V : Matrix n n R,
      F = f.mapMatrix V + (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S) := by
  rw [doubleOrbitTangent, Submodule.mem_sup]
  constructor
  · rintro ⟨_, ⟨V, rfl⟩, _, ⟨U, rfl⟩, rfl⟩
    exact ⟨U, V, rfl⟩
  · rintro ⟨U, V, rfl⟩
    exact ⟨_, ⟨V, rfl⟩, _, ⟨U, rfl⟩, rfl⟩

/-- Regular infinitesimal directions inside the double-orbit tangent space. -/
def regularInDoubleOrbit : Submodule K (doubleOrbitTangent f A) :=
  (regularDirections f n).comap (doubleOrbitTangent f A).subtype

/-- The regular part is the inverse image of the right-frame directions
along the inclusion of the tangent space. -/
theorem regularInDoubleOrbit_def :
    regularInDoubleOrbit f A =
      (regularDirections f n).comap (doubleOrbitTangent f A).subtype := by rfl

@[simp] theorem mem_regularInDoubleOrbit_iff (F : doubleOrbitTangent f A) :
    F ∈ regularInDoubleOrbit f A ↔ F.val ∈ regularDirections f n := Iff.rfl

end Frame

variable [CommRing K] [Semiring R] [Ring S] [Algebra K R] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : R →ₐ[K] S) (A : GL n S)

/-- Contribution of the left frame modulo the regular right frame. -/
def leftFrameClass :
    Matrix n n R →ₗ[K] (doubleOrbitTangent f A) ⧸ regularInDoubleOrbit f A :=
  letI : AddCommGroup (Matrix n n R) := Module.addCommMonoidToAddCommGroup K
  (Submodule.quotientComapEquivSupQuotient
    (regularDirections f n) (leftFrameMap f A)).toLinearMap.comp
      ((regularDirections f n).comap (leftFrameMap f A)).mkQ

/-- The left frame accounts for all tangent classes. -/
theorem leftFrameClass_surjective : Function.Surjective (leftFrameClass f A) :=
  letI : AddCommGroup (Matrix n n R) := Module.addCommMonoidToAddCommGroup K
  (Submodule.quotientComapEquivSupQuotient
    (regularDirections f n) (leftFrameMap f A)).surjective.comp (Submodule.mkQ_surjective _)

/-- The class of an infinitesimal left frame is represented by its conjugate. -/
theorem leftFrameClass_apply (U : Matrix n n R) :
    leftFrameClass f A U = Submodule.Quotient.mk (p := regularInDoubleOrbit f A)
      ⟨leftFrameMap f A U, leftFrameMap_mem_doubleOrbitTangent f A U⟩ :=
  letI : AddCommGroup (Matrix n n R) := Module.addCommMonoidToAddCommGroup K
  Submodule.quotientComapEquivSupQuotient_apply_mk (regularDirections f n) (leftFrameMap f A) U

/-- The regular part of a two-frame representative drops out of the quotient. -/
theorem mkQ_eq_leftFrameClass (F : doubleOrbitTangent f A) (U V : Matrix n n R)
    (h : F.val = f.mapMatrix V + (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S)) :
    Submodule.Quotient.mk (p := regularInDoubleOrbit f A) F = leftFrameClass f A U := by
  rw [leftFrameClass_apply]
  symm
  apply (Submodule.Quotient.eq' (regularInDoubleOrbit f A)).mpr
  rw [mem_regularInDoubleOrbit_iff, mem_regularDirections_iff]
  refine ⟨V, ?_⟩
  change f.mapMatrix V = -((↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S)) + F.val
  rw [h, add_comm (f.mapMatrix V), neg_add_cancel_left]

/-- A left-frame change vanishes precisely when its conjugate is regular. -/
theorem leftFrameClass_eq_zero_iff (U : Matrix n n R) :
    leftFrameClass f A U = 0 ↔
      ∃ V : Matrix n n R, f.mapMatrix U * (A : Matrix n n S) = A * f.mapMatrix V := by
  let : AddCommGroup (Matrix n n R) := Module.addCommMonoidToAddCommGroup K
  change Submodule.quotientComapEquivSupQuotient (regularDirections f n) (leftFrameMap f A)
    (((regularDirections f n).comap (leftFrameMap f A)).mkQ U) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    mem_regularDirections_iff]
  change (∃ V, f.mapMatrix V = (↑(A⁻¹) : Matrix n n S) * f.mapMatrix U * (A : Matrix n n S)) ↔ _
  exact exists_congr fun V ↦ by rw [mul_assoc, eq_comm, Units.inv_mul_eq_iff_eq_mul]

section Transport

variable {K B S n : Type*} [CommRing K] [Semiring B] [Ring S] [Algebra K B] [Algebra K S]
    [Fintype n] [DecidableEq n] (f : B →ₐ[K] S) (A : GL n S) (L R : GL n B)

local notation "φ" => Units.map (MonoidHom.ofClass (RingHom.mapMatrix (f : B →+* S)))
variable (A' : GL n S)
    (hA' : (A' : Matrix n n S) = f.mapMatrix L * (A : Matrix n n S) * f.mapMatrix R)

private def rightFrameChange :
    Matrix n n S ≃ₗ[K] Matrix n n S :=
  DistribMulAction.toLinearEquiv K _ (ConjAct.toConjAct (φ R)⁻¹)

private theorem map_rightFrameChange_regular :
    (regularDirections f n).map (rightFrameChange f R).toLinearMap = regularDirections f n := by
  let e := DistribMulAction.toLinearEquiv K (Matrix n n B) (ConjAct.toConjAct R⁻¹)
  have he : (rightFrameChange f R).toLinearMap.comp f.toLinearMap.mapMatrix =
      f.toLinearMap.mapMatrix.comp e.toLinearMap := by
    refine LinearMap.ext fun X ↦ ?_
    change ConjAct.toConjAct (φ R)⁻¹ • f.mapMatrix X =
      f.mapMatrix (ConjAct.toConjAct R⁻¹ • X)
    simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv,
      ← map_inv, Units.coe_map, _root_.map_mul]
    rfl
  unfold regularDirections
  exact LinearMap.map_range_eq_range_of_comp_eq _ e.surjective he.symm

include hA'

private theorem rightFrameChange_leftFrameMap (X : Matrix n n B) :
    rightFrameChange f R (leftFrameMap f A X) =
      leftFrameMap f A' ((L : Matrix n n B) * X * (↑(L⁻¹) : Matrix n n B)) := by
  rw [show A' = φ L * A * φ R from Units.ext hA']
  change ConjAct.toConjAct (φ R)⁻¹ • leftFrameMap f A X = _
  simp only [ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, inv_inv]
  have hu (P : GL n B) : f.mapMatrix P.val = (φ P).val := by rfl
  simp only [leftFrameMap_apply, _root_.mul_inv_rev, Units.val_mul, _root_.map_mul, hu, map_inv,
    _root_.mul_assoc, Units.inv_mul_cancel_left]

private theorem map_rightFrameChange_left :
    (leftFrameMap f A).range.map (rightFrameChange f R).toLinearMap =
      (leftFrameMap f A').range := by
  let e := DistribMulAction.toLinearEquiv K (Matrix n n B) (ConjAct.toConjAct L)
  have he : (rightFrameChange f R).toLinearMap.comp (leftFrameMap f A) =
      (leftFrameMap f A').comp e.toLinearMap := by
    refine LinearMap.ext fun X ↦ ?_
    change rightFrameChange f R (leftFrameMap f A X) =
      leftFrameMap f A' (ConjAct.toConjAct L • X)
    rw [ConjAct.units_smul_def]
    exact rightFrameChange_leftFrameMap f A L R A' hA' X
  exact LinearMap.map_range_eq_range_of_comp_eq _ e.surjective he.symm

private theorem map_rightFrameChange_doubleOrbitTangent :
    (doubleOrbitTangent f A).map (rightFrameChange f R).toLinearMap =
      doubleOrbitTangent f A' := by
  rw [doubleOrbitTangent, doubleOrbitTangent, Submodule.map_sup,
    map_rightFrameChange_left f A L R A' hA', map_rightFrameChange_regular]

/-- Transport the tangent quotient along a given factorization of `A'` by
regular frame changes, for instance a Smith factorization. -/
def tangentQuotientEquivOfFrames :
    ((doubleOrbitTangent f A) ⧸ regularInDoubleOrbit f A) ≃ₗ[K]
      (doubleOrbitTangent f A') ⧸ regularInDoubleOrbit f A' :=
  Submodule.Subquotient.congr (rightFrameChange f R)
    (map_rightFrameChange_doubleOrbitTangent f A L R A' hA') (map_rightFrameChange_regular f R)

/-- On representatives, transport is conjugation by the inverse right frame. -/
@[simp] theorem tangentQuotientEquivOfFrames_mk (X : doubleOrbitTangent f A) :
    tangentQuotientEquivOfFrames f A L R A' hA' (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (p := regularInDoubleOrbit f A')
        ⟨f.mapMatrix (R⁻¹ : GL n B).val * X.val * f.mapMatrix R.val, by
          change rightFrameChange f R X.val ∈ doubleOrbitTangent f A'
          rw [← map_rightFrameChange_doubleOrbitTangent f A L R A' hA']
          exact Submodule.mem_map_of_mem X.property⟩ := by
  exact Submodule.Subquotient.congr_mk _ _ _ X

/-- Left-frame classes are transported by conjugating the infinitesimal left frame. -/
@[simp] theorem tangentQuotientEquivOfFrames_leftFrameClass (U : Matrix n n B) :
    tangentQuotientEquivOfFrames f A L R A' hA' (leftFrameClass f A U) =
      leftFrameClass f A' ((L : Matrix n n B) * U * (↑(L⁻¹) : Matrix n n B)) := by
  rw [leftFrameClass_apply, tangentQuotientEquivOfFrames_mk, leftFrameClass_apply]
  apply congrArg Submodule.Quotient.mk
  exact Subtype.ext (rightFrameChange_leftFrameMap f A L R A' hA' U)

/-- Transport back from the new frame conjugates by the right frame. -/
@[simp] theorem tangentQuotientEquivOfFrames_symm_mk (X : doubleOrbitTangent f A') :
    (tangentQuotientEquivOfFrames f A L R A' hA').symm (Submodule.Quotient.mk X) =
      Submodule.Quotient.mk (p := regularInDoubleOrbit f A)
        ⟨f.mapMatrix R.val * X.val * f.mapMatrix (R⁻¹ : GL n B).val, by
          change (rightFrameChange f R).symm X.val ∈ doubleOrbitTangent f A
          rw [← Submodule.mem_map_equiv, map_rightFrameChange_doubleOrbitTangent f A L R A' hA']
          exact X.property⟩ := by
  unfold tangentQuotientEquivOfFrames regularInDoubleOrbit
  rw [Submodule.Subquotient.congr_symm, Submodule.Subquotient.congr_mk]
  rfl

/-- Transport back from Smith coordinates on an infinitesimal left frame. -/
@[simp] theorem tangentQuotientEquivOfFrames_symm_leftFrameClass (U : Matrix n n B) :
    (tangentQuotientEquivOfFrames f A L R A' hA').symm (leftFrameClass f A' U) =
      leftFrameClass f A ((↑(L⁻¹) : Matrix n n B) * U * (L : Matrix n n B)) := by
  rw [LinearEquiv.symm_apply_eq, tangentQuotientEquivOfFrames_leftFrameClass]
  simp [mul_assoc]

end Transport

end Matrix.GeneralLinearGroup
