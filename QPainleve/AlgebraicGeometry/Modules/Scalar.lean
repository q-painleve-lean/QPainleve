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

@[simp] theorem moduleScalar_one : moduleScalar V 1 = 𝟙 V := by
  apply Mod.hom_ext
  exact globalSectionsSmul_one _

theorem moduleScalar_mul (r s : Γ(Y, ⊤)) :
    moduleScalar V (r * s) = moduleScalar V s ≫ moduleScalar V r := by
  apply Mod.hom_ext
  exact globalSectionsSmul_mul _ _ _

@[reassoc] theorem moduleScalar_naturality {V W : Mod Y.Modules A} (f : V ⟶ W) (r : Γ(Y, ⊤)) :
    moduleScalar V r ≫ f = f ≫ moduleScalar W r := by
  apply Mod.hom_ext
  exact globalSectionsSmul_naturality _ _

end AlgebraicGeometry.Scheme.Modules
