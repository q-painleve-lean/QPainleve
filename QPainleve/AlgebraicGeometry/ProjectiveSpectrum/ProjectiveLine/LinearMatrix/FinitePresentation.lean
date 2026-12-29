/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.LinearMatrix
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Abelian

/-! # Finite presentation of the cokernel of a linear matrix -/

public section

open AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable {R : Type u} [CommRing R] {I J : Type} [Finite I] [Finite J]
    {B : Matrix J I (Fin 2 → R)} {M : (projectiveLine R).Modules}

/-- A sheaf with a linear presentation is finitely presented, even
without any Noetherian hypothesis on the base. -/
theorem HasLinearPresentation.isFinitePresentation (h : HasLinearPresentation R M B) :
    M.IsFinitePresentation := by
  obtain ⟨-, ⟨e⟩⟩ := hasLinearPresentation_iff_mono_and_nonempty_iso_cokernel.mp h
  exact (Scheme.Modules.isFinitePresentation _).prop_of_iso e.symm
    (isFinitePresentation_cokernel (linearMatrixEquiv R I J B))

end TauCeti.AlgebraicGeometry.projectiveLine
