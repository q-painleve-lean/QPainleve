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

variable (R : Type*) {A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
    (T : Module.End A M)

/-- Scalar eigenspaces are unchanged on forgetting the larger ring of operators. -/
theorem restrictScalars_eigenspace_algebraMap (c : R) :
    (T.eigenspace (algebraMap R A c)).restrictScalars R =
      eigenspace (T.restrictScalars R) c := by
  ext
  simp [algebraMap_smul A]

/-- An endomorphism over a larger algebra has only finitely many scalar
eigenvalues if the module is Noetherian over the algebra and torsion-free
over the scalar domain. The module can have infinite scalar rank. -/
theorem finite_hasEigenvalue_restrictScalars [IsDomain R] [IsTorsionFree R M]
    [IsNoetherian A M] :
    {c | HasEigenvalue (T.restrictScalars R) c}.Finite := by
  let E := fun c ↦ T.eigenspace (algebraMap R A c)
  have hi : iSupIndep E := by
    rw [← Submodule.iSupIndep_restrictScalars_iff R]
    simp only [E, restrictScalars_eigenspace_algebraMap]
    exact eigenspaces_iSupIndep _
  refine (Submodule.finite_ne_bot_of_iSupIndep hi).subset fun c hc h ↦ hc ?_
  change eigenspace (T.restrictScalars R) c = ⊥
  rw [← restrictScalars_eigenspace_algebraMap, show T.eigenspace (algebraMap R A c) = ⊥ from h]
  exact Submodule.restrictScalars_bot ..

end Module.End
