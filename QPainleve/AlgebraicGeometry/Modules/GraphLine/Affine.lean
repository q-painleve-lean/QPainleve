/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Detection
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated

/-! # The graph-line criterion for affine morphisms -/

public section

open TauCeti.AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]

/-- For an affine morphism finiteness and affine support follow from
invertibility of the direct image of a quasi-coherent module. -/
theorem graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom
    (M : Core X.Modules) [M.of.IsQuasicoherent] :
    f.graphLineProperty M ↔ SheafOfModules.isInvertible Y ((pushforward f).obj M.of) := by
  refine ⟨fun h ↦ h.isInvertible_pushforward, fun h ↦ ?_⟩
  have := (Scheme.Modules.isFiniteLocallyFree_iff_isLocallyFree_and_isFiniteType _).mp
    (Y.isInvertible_le_isFiniteLocallyFree _ h)
  have := this.2
  have := f.isFiniteType_of_pushforward_of_isAffineHom M.of
  exact (f.graphLineProperty_iff M).mpr ⟨inferInstance,
    fun U ↦ M.of.finite_sections_of_isAffineOpen U.val U.property, inferInstance, h⟩

end AlgebraicGeometry.Scheme.Hom
