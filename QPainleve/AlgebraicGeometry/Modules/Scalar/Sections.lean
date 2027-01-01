/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Linear

/-! # Evaluation of scalar multiples of sheaf morphisms on sections -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules}

/-- Scalar multiplication on sheaf morphisms gives scalar multiplication
on sections over each open, through the structural action of the base. -/
@[simp] theorem Hom.smul_app_apply (r : R) (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    letI := sectionsBaseModule R N U
    (r • φ).app U x = r • φ.app U x := by
  let := sectionsBaseModule R N U
  rw [smul_eq_comp_globalSectionsSmul, Hom.comp_app, ConcreteCategory.comp_apply,
    globalSectionsSmul_app_apply]
  change _ = (X.baseRingToStructurePresheaf R).app (.op U) r • φ.app U x
  rw [Scheme.baseRingToStructurePresheaf_app]
  rfl

end AlgebraicGeometry.Scheme.Modules
