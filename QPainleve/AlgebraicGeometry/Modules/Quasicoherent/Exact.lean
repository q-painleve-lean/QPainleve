/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

import TauCeti.Algebra.Category.FGModuleCat.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.Modules.FiniteType

/-! # Quasi-coherence and finite generation in short exact sequences -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.ShortComplex.ShortExact

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- A quotient of quasi-coherent sheaves is quasi-coherent, and inherits finite
type from the middle term alone. -/
theorem isQuasicoherent_and_isFiniteType_X₃ (hs : S.ShortExact)
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType] :
    S.X₃.IsQuasicoherent ∧ S.X₃.IsFiniteType := by
  have := hs.epi_g
  exact ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isColimit_cokernelCofork
    hs.gIsCokernel ‹S.X₁.IsQuasicoherent› ‹S.X₂.IsQuasicoherent›, isFiniteType_of_epi S.g⟩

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
