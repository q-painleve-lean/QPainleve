/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.Geometry.Toric.BaseChange.Fan.Map
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.Geometry.Toric.BaseChange.FunctionField
import QPainleve.Geometry.Toric.Fan.StarSubdivision.Tower.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition

/-!
# Modifications from toric subdivisions

The projection of a regular surface fan subdivision factors into closed point blowups.
This gives a modification over a field and on the complex realization.
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace TauCeti.Toric.Fan

universe u

section

variable (k : Type u) [Field k] {N V : Type u} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The morphism induced by a subdivision of nonempty regular surface fans
is proper and birational, since it factors into closed point blowups. -/
theorem IsSubdivision.isModification_finiteFanSchemeHom (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hΦ₀ : Nonempty Φ.cones)
    (hN : Module.finrank ℤ N = 2) : IsModification (h.toFanHom.finiteFanSchemeHom k) := by
  let : Nonempty Φ.cones := hΦ₀
  let s := Φ.finiteFanSchemeToSpec k
  obtain ⟨_, _, T, e, hT, he, -⟩ := h.exists_toric_subdivision_blowup_tower_with k hΦ hΨ hN
    s (fun {_} _ _ ↦ True) (by intros; trivial)
  let : SmoothOfRelativeDimension 2 s :=
    hN ▸ Φ.smoothOfRelativeDimension_finiteFanSchemeToSpec (R := k) hΦ
  have : IsModification T.toBase :=
    hT.isClosedPointTower.isModification_of_smoothOfRelativeDimension_two s
  rw [← he]
  infer_instance

end

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
  {i : N →+ V} {Φ Ψ : Fan i}

/-- The morphism of complex realizations induced by a subdivision of nonempty
regular surface fans is a modification. -/
theorem IsSubdivision.isModification_algebraicMap (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hΦ₀ : Nonempty Φ.cones)
    (hN : Module.finrank ℤ N = 2) : IsModification h.toFanHom.algebraicMap := by
  have := h.isModification_finiteFanSchemeHom ℂ hΦ hΨ hΦ₀ hN
  rw [h.toFanHom.algebraicMap_eq_finiteFanSchemeHom]
  infer_instance

end TauCeti.Toric.Fan
