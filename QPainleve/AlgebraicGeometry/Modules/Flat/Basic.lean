/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat.Basic

/-! # Relative flatness over the identity -/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} {M : X.Modules}

/-- Flatness over the identity is stalkwise flatness over the local rings. -/
theorem isFlatOver_id_iff :
    M.IsFlatOver (𝟙 X) ↔ ∀ x : X, Module.Flat (X.presheaf.stalk x) (M.presheaf.stalk x) := by
  rw [isFlatOver_iff]
  apply forall_congr'
  intro x
  rw [Scheme.Hom.stalkMap_id]
  rfl

variable [M.IsQuasicoherent]

/-- A flat module sheaf has flat sections over each affine open. -/
theorem IsFlatOver.flat_sections_id (h : M.IsFlatOver (𝟙 X)) {U : X.Opens}
    (hU : IsAffineOpen U) : Module.Flat Γ(X, U) Γ(M, U) := by
  have H := isFlatOver_iff_flat_sections.mp h ⟨U, hU⟩ ⟨U, hU⟩ le_rfl
  change @Module.Flat Γ(X, U) Γ(M, U) _ _
    (Module.compHom _ ((𝟙 X : X ⟶ X).appLE U U le_rfl).hom) at H
  have he : (𝟙 X : X ⟶ X).appLE U U le_rfl = 𝟙 _ :=
    (Hom.app_eq_appLE (𝟙 X) (U := U)).symm.trans (Scheme.Hom.id_app U)
  rw [he] at H
  exact H

end AlgebraicGeometry.Scheme.Modules
