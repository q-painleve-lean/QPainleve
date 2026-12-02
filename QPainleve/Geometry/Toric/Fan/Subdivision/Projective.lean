/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Projective
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Complex

/-!
# Projectivity of complex toric surfaces

The comparison with the fan scheme over `ℂ` gives projectivity of the complex
realization of a complete regular surface fan.
-/

public section

open AlgebraicGeometry CategoryTheory Module
open TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V}

/-- The complex realization of a complete regular surface fan is projective over `ℂ`. -/
theorem isProjectiveOver_algebraicRealization_of_isComplete (Φ : Fan i)
    (hΦ : Φ.IsRegular) (hc : Φ.IsComplete) (b : Basis (Fin 2) ℤ N) :
    Φ.algebraicRealization.IsProjectiveOver ℂ := by
  let : (Φ.finiteFanScheme ℂ).IsProjectiveOver ℂ :=
    Φ.isProjectiveOver_finiteFanScheme_of_isComplete ℂ hΦ hc b
  let e := Φ.finiteFanSchemeComplexIso
  let : e.hom.IsOver (Spec (.of ℂ)) :=
    ⟨Φ.finiteFanSchemeComplexIso_hom_comp_algebraicRealizationStructureMap⟩
  exact Scheme.IsProjectiveOver.of_isClosedImmersion ℂ e.inv

end TauCeti.Toric.Fan
