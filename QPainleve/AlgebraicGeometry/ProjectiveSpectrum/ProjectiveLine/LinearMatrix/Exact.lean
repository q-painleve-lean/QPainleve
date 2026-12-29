/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Exact
public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix.FinitePresentation

/-! # Exact presentations under a change of coefficients -/

public section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.Limits

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {I J : Type} [Finite I] [Finite J]
    {B : Matrix J I (Fin 2 → R)} {M : (projectiveLine R).Modules}

/-- Flatness of the cokernel over the base suffices for arbitrary
coefficient extension of a short exact linear presentation. -/
theorem HasLinearPresentation.baseChange (h : HasLinearPresentation R M B)
    (A : Type u) [CommRing A] [Algebra R A]
    (hM : M.IsFlatOver (projectiveLine R ↘ Spec (.of R))) :
    HasLinearPresentation A ((pullback (baseChangeProjection R A)).obj M)
      (B.map fun v i ↦ algebraMap R A (v i)) := by
  have := h.isFinitePresentation
  obtain ⟨g, w, hs⟩ := (hasLinearPresentation_iff R B).mp h
  obtain ⟨g', w', ⟨i⟩, -⟩ := exists_iso_map_linearMatrixEquiv R A B g w (Iso.refl _)
  apply (hasLinearPresentation_iff A _).mpr
  exact ⟨g', w', ShortComplex.shortExact_of_iso i
    (shortExact_map_pullback_of_isPullback_of_isFlatOver_X₃
      (isPullback_baseChangeProjection R A) hs hM)⟩

end TauCeti.AlgebraicGeometry.projectiveLine
