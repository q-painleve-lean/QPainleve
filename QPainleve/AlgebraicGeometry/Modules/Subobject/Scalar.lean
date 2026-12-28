/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Scalar units preserve subobjects -/

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

universe u

variable {Y : Scheme.{u}}

/-- Scalar units preserve every subobject. -/
theorem scalar_preserves {M : Y.Modules} (U : Subobject M) (g : M ≅ M)
    (u : Γ(Y, ⊤)ˣ) (hu : g.hom = M.globalSectionsSmul u) :
    Subobject.mapIsoToOrderIso g U = U := by
  rw [Subobject.mapIsoToOrderIso_apply, ← Subobject.mk_arrow U, Subobject.map_mk,
    Subobject.mk_arrow]
  refine Subobject.mk_eq_of_comm _ (asIso ((U : Y.Modules).globalSectionsSmul u)) ?_
  rw [hu]
  exact globalSectionsSmul_naturality U.arrow _

end AlgebraicGeometry.Scheme.Modules
