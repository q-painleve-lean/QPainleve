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

end AlgebraicGeometry.Scheme.Modules
