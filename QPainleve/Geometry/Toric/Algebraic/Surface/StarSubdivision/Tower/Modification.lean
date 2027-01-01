/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Basic
public import TauCeti.Geometry.Toric.Algebraic.BaseChange.Morphism
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision.Basic

import QPainleve.AlgebraicGeometry.Blowup.Tower.Modification
import QPainleve.Geometry.Toric.Algebraic.Surface.StarSubdivision.Tower.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Modification.Composition
import TauCeti.Geometry.Toric.Algebraic.BaseChange.FieldFibres

/-!
# Modifications from toric subdivisions

The projection of a regular surface fan subdivision factors into closed point blowups.
This gives a modification over a field.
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
theorem IsSubdivision.isModification_schemeMap (h : Ψ.IsSubdivision Φ)
    (hΦ : Φ.IsRegular) (hΨ : Ψ.IsRegular) (hΦ₀ : Nonempty Φ.cones)
    (hN : Module.finrank ℤ N = 2) : IsModification (h.toFanHom.schemeMap k) := by
  let : Nonempty Φ.cones := hΦ₀
  let s := Φ.finiteFanSchemeToSpec k
  obtain ⟨_, _, T, e, hT, he, -⟩ := h.exists_toric_subdivision_blowup_tower_with k hΦ hΨ hN
    s (fun {_} _ _ ↦ True) (by intros; trivial)
  let : SmoothOfRelativeDimension 2 s :=
    hN ▸ hΦ.smoothOfRelativeDimension_finiteFanSchemeToSpec k
  have : IsModification T.toBase :=
    hT.isClosedPointTower.isModification_of_smoothOfRelativeDimension_two s
  rw [← he]
  infer_instance

end

end TauCeti.Toric.Fan
