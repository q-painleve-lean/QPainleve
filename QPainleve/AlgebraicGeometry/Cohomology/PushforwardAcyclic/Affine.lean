/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.AlgebraicGeometry.Cohomology.Affine

/-! # Higher cohomology of direct images from affine schemes -/

public section

open CategoryTheory TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The direct image of a quasi-coherent sheaf along an affine morphism
from an affine scheme has vanishing higher cohomology. -/
theorem subsingleton_cohomology_succ_pushforward_of_isAffineHom
    {Z X : Scheme.{u}} [IsAffine Z] (j : Z ⟶ X) [IsAffineHom j]
    (M : Z.Modules) [M.IsQuasicoherent] (n : ℕ) :
    Subsingleton (Cohomology ((pushforward j).obj M) (n + 1)) := by
  have := subsingleton_cohomology_succ_of_isAffine M n
  let t := (j.cohomologyPushforwardIsoOfIsAffineHom M (n + 1)).addCommGroupIsoToAddEquiv
  exact t.injective.subsingleton

end AlgebraicGeometry.Scheme.Modules
