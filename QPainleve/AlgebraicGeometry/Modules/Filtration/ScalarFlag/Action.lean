/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action

/-! # Rescaling the section acting on a scalar flag -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {A : Y.Modules} [MonObj A]

/-- Multiplying both the boundary section and its prescribed eigenvalues by
the same coefficient preserves the lowering equations. -/
theorem IsScalarFlag.smul_action {n : ℕ} {W : Mod Y.Modules A} {b : 𝟙_ Y.Modules ⟶ A}
    {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ} {U V : Subobject W.X}
    {P : Fin (n + 1) → Subobject W.X} (h : IsScalarFlag (Action.operator W b) t d U V P)
    (s : Γ(Y, ⊤)) :
    IsScalarFlag (Action.operator W (globalSectionsSmul _ s ≫ b))
      (fun r ↦ t r * s) d U V P where
  __ := h
  scalar r := Action.scalar_smul W (h.scalar r) s

end AlgebraicGeometry.Scheme.Modules.Filtration
