/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module


public import QPainleve.AlgebraicGeometry.Modules.InternalHom.Sections
public import TauCeti.AlgebraicGeometry.Modules.Linear
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
public import TauCeti.AlgebraicGeometry.Cohomology.Pullback

/-! # Pullback on global sections of an internal Hom -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

universe u

variable {X Y : Scheme.{u}} (g : Y ⟶ X) {M N : X.Modules}

/-- The internal Hom comparison takes the pullback of a section
representing a sheaf map to the section representing its pullback. -/
theorem internalHomSectionsEquiv_app_pullbackSections (s : Γ((ihom M).obj N, ⊤)) :
    internalHomSectionsEquiv
        ((((pullback g).ihomComparison M).app N).app ⊤ (g.pullbackSections _ ⊤ s)) =
      (pullback g).map (internalHomSectionsEquiv s) := by
  rw [internalHomSectionsEquiv_apply, internalHomSectionsEquiv_apply]
  erw [g.pullback_map_uncurry' (M := M) (N := N),
    ← Category.assoc, ← unitHomEquivTop_symm_pullbackSections,
    unitHomEquivTop_symm_comp]

/-- Pullback on ordinary morphisms is cohomological pullback on the
internal Hom followed by the internal Hom comparison. -/
theorem homAddEquivCohomologyZeroIhom_pullback_map (f : M ⟶ N) :
    homAddEquivCohomologyZeroIhom _ _ ((pullback g).map f) =
      cohomologyMap (((pullback g).ihomComparison M).app N) 0
        (g.cohomologyPullback _ 0 (homAddEquivCohomologyZeroIhom M N f)) := by
  apply (cohomologyZeroEquiv _).injective
  apply internalHomSectionsEquiv.injective
  erw [cohomologyZeroEquiv_cohomologyMap, cohomologyZeroEquiv_cohomologyPullback,
    g.internalHomSectionsEquiv_app_pullbackSections,
    cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom,
    cohomologyZeroEquiv_homAddEquivCohomologyZeroIhom]
  erw [internalHomSectionsEquiv_apply, internalHomSectionsEquiv_apply,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, uncurry'_curry', uncurry'_curry']

end AlgebraicGeometry.Scheme.Hom
