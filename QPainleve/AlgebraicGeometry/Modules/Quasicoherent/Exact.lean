/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

import TauCeti.Algebra.Category.FGModuleCat.Exact

/-! # Finite generation of affine sections in a short exact sequence -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- If both end terms are quasi-coherent and their sections on an affine open
are finitely generated, the middle term has finitely generated sections there. -/
theorem finite_sections_of_shortExact
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : X.affineOpens)
    [Module.Finite Γ(X, U) Γ(S.X₁, U)] [Module.Finite Γ(X, U) Γ(S.X₃, U)] :
    Module.Finite Γ(X, U) Γ(S.X₂, U) := by
  exact (ModuleCat.isFG_iff _).mp <|
    (ModuleCat.isFG Γ(X, U)).prop_X₂_of_shortExact (shortExact_map_sectionsFunctor hS U.property)
      ((ModuleCat.isFG_iff _).mpr ‹Module.Finite Γ(X, U) Γ(S.X₁, U)›)
      ((ModuleCat.isFG_iff _).mpr ‹Module.Finite Γ(X, U) Γ(S.X₃, U)›)

end CategoryTheory.ShortComplex.ShortExact
