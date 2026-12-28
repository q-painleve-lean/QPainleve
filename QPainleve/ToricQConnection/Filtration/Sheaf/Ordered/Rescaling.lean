/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Basic

/-! # Independence of normalization on each ray -/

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

variable {I D : Type*} {n : I → ℕ} {L : D → Y.Modules}
    {j : ∀ m, L m ⟶ A} {w : D → I → ℤ} {b : I → (𝟙_ Y.Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ} {X : RayDiagram n A}

theorem IsOrdered.rescale (h : IsOrdered j w b t d X) (s : I → Γ(Y, ⊤)) :
    IsOrdered j w (fun i ↦ globalSectionsSmul _ (s i) ≫ b i)
      (fun i r ↦ t i r * s i) d X where
  __ := h
  flags i := (h.flags i).smul_action (s i)

/-- A different generator of each boundary line gives the very same full
subcategory when the scalar values are changed in the same normalization. -/
theorem isOrdered_rescale_iff (s : I → Γ(Y, ⊤)ˣ) :
    IsOrdered j w (fun i ↦ globalSectionsSmul _ ↑(s i) ≫ b i)
      (fun i r ↦ t i r * ↑(s i)) d X ↔ IsOrdered j w b t d X := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.rescale (fun i ↦ ↑(s i))⟩
  simpa only [← Category.assoc, ← globalSectionsSmul_mul, mul_assoc,
    Units.mul_inv, globalSectionsSmul_one, Category.id_comp, mul_one] using
    h.rescale (fun i ↦ ↑(s i)⁻¹)

end AlgebraicGeometry.Scheme.Modules.Filtration
