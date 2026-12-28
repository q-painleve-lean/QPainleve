/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod
public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Global scalar endomorphisms of module objects -/

public noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A] (V : Mod Y.Modules A)

/-- A global scalar acts linearly for the algebra action. -/
def moduleScalar (r : Γ(Y, ⊤)) : V ⟶ V :=
  Mod.Hom.mk' (V.X.globalSectionsSmul r) (by
    change _ = A ◁ V.X.globalSectionsSmul r ≫ _
    rw [whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality])

@[simp] theorem moduleScalar_hom (r : Γ(Y, ⊤)) :
    (moduleScalar V r).hom = V.X.globalSectionsSmul r := by rfl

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
