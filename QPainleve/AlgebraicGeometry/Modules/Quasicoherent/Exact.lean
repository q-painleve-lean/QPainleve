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
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections

/-! # Quasi-coherence and finite generation in exact sequences -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace CategoryTheory.ShortComplex

variable {X : Scheme.{u}} {S : ShortComplex X.Modules}

/-- A quotient of quasi-coherent sheaves is quasi-coherent, and inherits finite
type from the middle term alone. -/
theorem Exact.isQuasicoherent_and_isFiniteType_X₃ (hs : S.Exact) [Epi S.g]
    [S.X₁.IsQuasicoherent] [S.X₂.IsQuasicoherent] [S.X₂.IsFiniteType] :
    S.X₃.IsQuasicoherent ∧ S.X₃.IsFiniteType := by
  exact ⟨(SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_isColimit_cokernelCofork
    hs.gIsCokernel ‹S.X₁.IsQuasicoherent› ‹S.X₂.IsQuasicoherent›, isFiniteType_of_epi S.g⟩

/-- If both end terms are quasi-coherent and their sections on an affine open
are finitely generated, the middle term has finitely generated sections there. -/
theorem ShortExact.finite_sections_of_shortExact
    (hS : S.ShortExact) [S.X₁.IsQuasicoherent] [S.X₃.IsQuasicoherent] (U : X.affineOpens)
    [Module.Finite Γ(X, U) Γ(S.X₁, U)] [Module.Finite Γ(X, U) Γ(S.X₃, U)] :
    Module.Finite Γ(X, U) Γ(S.X₂, U) := by
  exact (ModuleCat.isFG_iff _).mp <|
    (ModuleCat.isFG Γ(X, U)).prop_X₂_of_shortExact (shortExact_map_sectionsFunctor hS U.property)
      ((ModuleCat.isFG_iff _).mpr ‹Module.Finite Γ(X, U) Γ(S.X₁, U)›)
      ((ModuleCat.isFG_iff _).mpr ‹Module.Finite Γ(X, U) Γ(S.X₃, U)›)

end CategoryTheory.ShortComplex

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory

variable {X : Scheme.{u}} {U : X.Opens} {M N : X.Modules} [M.IsQuasicoherent]

open CategoryTheory.Limits in
/-- Sections on an affine open vanish on the cokernel exactly when the
map on that open is surjective. -/
theorem Hom.subsingleton_cokernel_iff_surjective_app [N.IsQuasicoherent]
    (f : M ⟶ N) (hU : IsAffineOpen U) :
    Subsingleton Γ(cokernel f, U) ↔ Function.Surjective (f.app U) :=
  (sectionsCokernelEquiv f hU).toEquiv.subsingleton_congr.trans
    (Submodule.Quotient.subsingleton_iff.trans LinearMap.range_eq_top)

end AlgebraicGeometry.Scheme.Modules
