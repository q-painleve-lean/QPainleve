/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Scheme.AffineChart.Basic
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

/-! # Finite generation of sections over the coordinate ring of a chart -/

public section

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {X : Scheme.{u}} {A : Type u} [CommRing A] (j : Spec (.of A) ⟶ X)
    [IsOpenImmersion j]

/-- Over an affine chart the given coordinate ring acts finitely on
the sections of any finite type quasi-coherent module. -/
theorem finite_sections_chartRingEquiv (M : X.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] :
    letI := Module.compHom Γ(M, j ''ᵁ ⊤) j.chartRingEquiv.toRingHom
    Module.Finite A Γ(M, j ''ᵁ ⊤) := by
  have := M.finite_sections_of_isAffineOpen _ ((isAffineOpen_top _).image_of_isOpenImmersion j)
  exact Module.Finite.compHom_of_surjective j.chartRingEquiv.toRingHom j.chartRingEquiv.surjective

end AlgebraicGeometry.Scheme.Hom
