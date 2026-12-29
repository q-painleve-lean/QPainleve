/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Exact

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
  have hs := shortExact_map_sectionsFunctor hS U.property
  apply Module.Finite.of_exact (f := S.f.appₗ U) (g := S.g.appₗ U)
  · rw [Hom.coe_appₗ, Hom.coe_appₗ]
    exact (moduleCat_exact_iff_function_exact _).mp hs.exact
  · rw [Hom.coe_appₗ]
    exact hs.moduleCat_surjective_g

end CategoryTheory.ShortComplex.ShortExact

namespace AlgebraicGeometry.Scheme.Modules

export CategoryTheory.ShortComplex.ShortExact (finite_sections_of_shortExact)

end AlgebraicGeometry.Scheme.Modules
