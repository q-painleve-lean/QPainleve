/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Detection of vanishing and finiteness by direct image -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Sections on an affine source detect a quasi-coherent module.
The morphism to the target need not be affine. -/
theorem isZero_pushforward_iff_of_isAffine [IsAffine X]
    (M : X.Modules) [M.IsQuasicoherent] :
    IsZero ((pushforward f).obj M) ↔ IsZero M := by
  refine ⟨fun h ↦ ?_, (pushforward f).map_isZero⟩
  have : Subsingleton Γ(M, ⊤) :=
    (Scheme.Modules.isZero_iff_subsingleton_sections _).mp h ⊤
  exact isZero_of_subsingleton_sections_top M

/-- Finiteness descends from the direct image along an affine morphism,
by restricting scalars on inverse images of affine opens. -/
theorem isFiniteType_of_pushforward_of_isAffineHom [IsAffineHom f]
    (M : X.Modules) [M.IsQuasicoherent] [((pushforward f).obj M).IsFiniteType] :
    M.IsFiniteType := by
  apply isFiniteType_of_forall_exists_finite_sections
  intro x
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top (f x))
  refine ⟨f ⁻¹ᵁ U, hU.preimage f, hx, ?_⟩
  let : Algebra Γ(Y, U) Γ(X, f ⁻¹ᵁ U) := (f.app U).hom.toAlgebra
  let : Module Γ(Y, U) Γ(M, f ⁻¹ᵁ U) := Module.compHom _ (f.app U).hom
  have : IsScalarTower Γ(Y, U) Γ(X, f ⁻¹ᵁ U) Γ(M, f ⁻¹ᵁ U) :=
    ⟨fun _ _ _ ↦ mul_smul _ _ _⟩
  have : Module.Finite Γ(Y, U) Γ(M, f ⁻¹ᵁ U) :=
    ((pushforward f).obj M).finite_sections_of_isAffineOpen U hU
  exact Module.Finite.of_restrictScalars_finite Γ(Y, U) _ _

end AlgebraicGeometry.Scheme.Hom
