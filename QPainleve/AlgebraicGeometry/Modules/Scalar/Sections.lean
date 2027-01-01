/-
Copyright (c) 2027 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Linear

/-! # Evaluation of scalar multiples of sheaf morphisms on sections -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    {M N : X.Modules}

/-- Scalar multiplication on sheaf morphisms gives scalar multiplication
on sections over each open, through the structural action of the base.
The global sections rule takes precedence for the canonical action at the top open. -/
@[simp low] theorem Hom.smul_app_apply (r : R) (φ : M ⟶ N) (U : X.Opens) (x : Γ(M, U)) :
    letI := sectionsBaseModule R N U
    (r • φ).app U x = r • φ.app U x := by
  let := sectionsBaseModule R N U
  exact congrArg (fun f ↦ f.hom x) (NatTrans.congr_app
    ((sectionsBasePresheafFunctor R (X := X)).map_smul r φ) (.op U))

end AlgebraicGeometry.Scheme.Modules
