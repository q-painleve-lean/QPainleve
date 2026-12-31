/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Linear
import TauCeti.AlgebraicGeometry.Modules.Tensor.GlobalSections

/-! # Linearity of tensor products over the base ring -/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- On a scheme over an affine base, tensoring on either side is linear
over the base ring. -/
instance instMonoidalLinear (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))] :
    MonoidalLinear R X.Modules where
  whiskerLeft_smul M _ _ r f := by
    rw [smul_eq_comp_globalSectionsSmul, whiskerLeft_comp, whiskerLeft_globalSectionsSmul,
      smul_eq_comp_globalSectionsSmul]
  smul_whiskerRight r _ _ f M := by
    rw [smul_eq_comp_globalSectionsSmul, comp_whiskerRight, globalSectionsSmul_whiskerRight,
      smul_eq_comp_globalSectionsSmul]

end AlgebraicGeometry.Scheme.Modules
