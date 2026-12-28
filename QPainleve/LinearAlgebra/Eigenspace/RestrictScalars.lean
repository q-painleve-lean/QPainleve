/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
import TauCeti.Algebra.Module.Submodule.RestrictScalars

/-! # Finiteness of scalar eigenvalues on a Noetherian module -/

public section

namespace Module.End

variable (R : Type*) {A M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

section

variable [Ring A] [Algebra R A] [Module A M] [IsScalarTower R A M] (T : Module.End A M)

/-- The kernel of a central scalar shift gives the scalar eigenspace
on restriction, even over a noncommutative operator ring. -/
@[simp] theorem restrictScalars_ker_sub_smul (c : R) :
    (LinearMap.ker (T - c • (1 : Module.End A M))).restrictScalars R =
      eigenspace (T.restrictScalars R) c := by
  ext
  simp [sub_eq_zero]

/-- An endomorphism over a larger algebra has only finitely many scalar
eigenvalues if the module is Noetherian over the algebra and torsion-free
over the scalar domain. The module can have infinite scalar rank. -/
theorem finite_hasEigenvalue_restrictScalars [IsDomain R] [IsTorsionFree R M]
    [IsNoetherian A M] :
    {c | HasEigenvalue (T.restrictScalars R) c}.Finite := by
  let E := fun c : R ↦ LinearMap.ker (T - c • (1 : Module.End A M))
  have hi : iSupIndep E := by
    rw [← Submodule.iSupIndep_restrictScalars_iff R]
    simp only [E, restrictScalars_ker_sub_smul]
    exact eigenspaces_iSupIndep _
  refine (Submodule.finite_ne_bot_of_iSupIndep hi).subset fun c hc h ↦ hc ?_
  change eigenspace (T.restrictScalars R) c = ⊥
  rw [← restrictScalars_ker_sub_smul, Submodule.restrictScalars_eq_bot_iff]
  exact h

end

/-- Scalar eigenspaces are unchanged on forgetting a commutative operator algebra. -/
@[simp] theorem restrictScalars_eigenspace_algebraMap
    [CommRing A] [Algebra R A] [Module A M] [IsScalarTower R A M]
    (T : Module.End A M) (c : R) :
    (T.eigenspace (algebraMap R A c)).restrictScalars R =
      eigenspace (T.restrictScalars R) c := by
  rw [eigenspace_def, algebraMap_smul A, restrictScalars_ker_sub_smul]

end Module.End
