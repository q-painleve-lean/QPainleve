/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.RingTheory.PicardGroup

/-! # The character of an algebra acting on a line -/

public noncomputable section

namespace Module.Invertible

variable (R A M : Type*) [CommSemiring R] [Semiring A] [Algebra R A]
    [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
    [Module.Invertible R M]

/-- The character through which the algebra acts on an invertible
module. This uses the scalar map to endomorphisms, with no choice of basis. -/
def actionCharacter : A →ₐ[R] R :=
  (AlgEquiv.ofBijective (Algebra.lsmul R R M : R →ₐ[R] Module.End R M)
    (toModuleEnd_bijective R M)).symm.toAlgHom.comp (Algebra.lsmul R R M)

/-- Evaluation of the character recovers the action. -/
@[simp] theorem actionCharacter_smul (a : A) (m : M) :
    actionCharacter R A M a • m = a • m := by
  let e := AlgEquiv.ofBijective (Algebra.lsmul R R M : R →ₐ[R] Module.End R M)
    (toModuleEnd_bijective R M)
  exact LinearMap.congr_fun (e.apply_symm_apply (Algebra.lsmul R R M a)) m

/-- An algebra map is the character exactly when it gives the prescribed action. -/
theorem eq_actionCharacter_iff (χ : A →ₐ[R] R) :
    χ = actionCharacter R A M ↔ ∀ (a : A) (m : M), χ a • m = a • m := by
  refine ⟨fun h ↦ h.symm ▸ actionCharacter_smul R A M, fun h ↦ ?_⟩
  ext a
  exact FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦
    (h a m).trans (actionCharacter_smul R A M a m).symm

/-- The character is invariant under isomorphism as an algebra module. -/
theorem actionCharacter_eq_of_equiv {N : Type*} [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N] [Module.Invertible R N] (e : M ≃ₗ[A] N) :
    actionCharacter R A M = actionCharacter R A N := by
  rw [eq_actionCharacter_iff]
  intro a n
  obtain ⟨m, rfl⟩ := e.surjective n
  exact ((e.restrictScalars R).map_smul _ m).symm.trans
    ((congrArg e (actionCharacter_smul R A M a m)).trans (e.map_smul a m))

/-- The kernel cuts out the full scheme-theoretic support of the line
as a module over the acting algebra. -/
theorem ker_actionCharacter :
    RingHom.ker (actionCharacter R A M).toRingHom = Module.annihilator A M := by
  ext a
  rw [RingHom.mem_ker, Module.mem_annihilator]
  change actionCharacter R A M a = 0 ↔ _
  refine ⟨fun h m ↦ ?_, fun h ↦ FaithfulSMul.eq_of_smul_eq_smul (α := M) fun m ↦ ?_⟩
  · rw [← actionCharacter_smul R A M a m, h, zero_smul]
  · rw [actionCharacter_smul, h, zero_smul]

end Module.Invertible
