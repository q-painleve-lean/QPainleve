/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections
public import TauCeti.CategoryTheory.Monoidal.Scalar

/-!
# The scalar action of global sections on modules
-/

public section

open CategoryTheory MonoidalCategory TauCeti

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The categorical action of a scalar on the tensor unit recovers
multiplication by the given global section on every module. -/
@[simp↓] theorem scalarRightHom_globalSectionsAction (L : X.Modules) (r : Γ(X, ⊤)) :
    (scalarRightHom L (globalSectionsAction (𝟙_ X.Modules) r)).asHom = L.globalSectionsSmul r := by
  rw [scalarRightHom_apply_asHom]
  rw [globalSectionsAction_apply]
  change (ρ_ L).inv ≫ L ◁ globalSectionsSmul _ r ≫ _ = _
  rw [whiskerLeft_globalSectionsSmul, globalSectionsSmul_naturality, Iso.inv_hom_id_assoc]

end AlgebraicGeometry.Scheme.Modules
