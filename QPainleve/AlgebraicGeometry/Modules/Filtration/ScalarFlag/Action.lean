/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic

/-! # Rescaling the section acting on a scalar flag -/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {M : Y.Modules} {n : ℕ} {b : M ⟶ M}
    {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ} {U V : Subobject M}
    {L : Fin (n + 1) → Subobject M}

/-- Rescaling an endomorphism and all prescribed eigenvalues preserves its scalar flag. -/
theorem IsScalarFlag.smul (h : IsScalarFlag b t d U V L) (s : Γ(Y, ⊤)) :
    IsScalarFlag (M.globalSectionsSmul s ≫ b) (fun r ↦ t r * s) d U V L where
  __ := h
  scalar i := factors_scalar_smul (h.scalar i) s

/-- A unit rescaling preserves and reflects the scalar flag condition. -/
theorem isScalarFlag_smul_iff (s : Γ(Y, ⊤)ˣ) :
    IsScalarFlag (M.globalSectionsSmul ↑s ≫ b) (fun r ↦ t r * ↑s) d U V L ↔
      IsScalarFlag b t d U V L := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul ↑s⟩
  simpa only [← Category.assoc, ← globalSectionsSmul_mul, mul_assoc,
    Units.mul_inv, globalSectionsSmul_one, Category.id_comp, mul_one] using h.smul ↑s⁻¹

variable {A : Y.Modules} [MonObj A]

/-- Multiplying both the boundary section and its prescribed eigenvalues by
the same coefficient preserves the lowering equations. -/
theorem IsScalarFlag.smul_action {n : ℕ} {W : Mod Y.Modules A} {b : 𝟙_ Y.Modules ⟶ A}
    {t : Fin n → Γ(Y, ⊤)} {d : Fin n → ℕ} {U V : Subobject W.X}
    {P : Fin (n + 1) → Subobject W.X} (h : IsScalarFlag (Action.operator W b) t d U V P)
    (s : Γ(Y, ⊤)) :
    IsScalarFlag (Action.operator W (globalSectionsSmul _ s ≫ b))
      (fun r ↦ t r * s) d U V P := by
  rw [Action.operator_smul]
  exact h.smul s

end AlgebraicGeometry.Scheme.Modules.Filtration
