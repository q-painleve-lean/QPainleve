/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.GraphLine.EssentialImage
public import QPainleve.AlgebraicGeometry.Cohomology.GlobalSections.Basic
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import QPainleve.AlgebraicGeometry.Modules.Pushforward.Detection

/-! # The graph-line criterion for affine morphisms -/

public section

open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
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

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
    [IsAffine X] (M : X.Modules) [M.IsQuasicoherent]

/-- On an affine scheme over a ring, graph lines are exactly the quasi-coherent
modules whose global sections are invertible over the base ring. -/
theorem graphLineProperty_iff_invertible_globalSections :
    (X ↘ Spec (.of R)).graphLineProperty (Core.mk M) ↔
      Module.Invertible R ((globalSectionsBaseFunctor R X).obj M) := by
  let f := X ↘ Spec (.of R)
  have : f.IsOver (Spec (.of R)) := ⟨by simp [specOverSpec_over, f]⟩
  let N := (pushforward f).obj M
  let e : (globalSectionsBaseFunctor R X).obj M ≅ (moduleSpecΓFunctor (R := .of R)).obj N :=
    ((pushforwardCompGlobalSectionsBaseIso (R := R) f).app M).symm ≪≫
      (globalSectionsBaseSpecIso R).app N
  rw [f.graphLineProperty_iff_isInvertible_pushforward_of_isAffineHom]
  constructor
  · intro h
    have := InvertibleSheaf.invertible_moduleSpecΓ_of (R₀ := R) ⟨N, h⟩
    exact Module.Invertible.congr e.symm.toLinearEquiv
  · intro h
    have := Module.Invertible.congr e.toLinearEquiv
    exact (SheafOfModules.isInvertible _).prop_of_iso (asIso N.fromTildeΓ)
      ((isInvertible_tilde_iff (moduleSpecΓFunctor.obj N)).mpr this)

end AlgebraicGeometry.Scheme.Modules
