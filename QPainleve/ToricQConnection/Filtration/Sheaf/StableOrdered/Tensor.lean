/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.ToricQConnection.Filtration.Sheaf.Ordered.Tensor.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Stability.Tensor
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Diagonal.Tensor
public import QPainleve.ToricQConnection.Filtration.Sheaf.StableOrdered.Basic

/-!
# Line twists on stable ordered modules

Tensoring the module, its integer steps and its ordered flags by the
same line on the test scheme preserves both index conditions. Tensoring
by the dual gives an inverse on each of the two groupoids.
-/

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.Obj
open TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

open RayDiagram Mod.Labelled

variable {Y : Scheme.{u}} (L : InvertibleSheaf Y)
    {I D : Type*} {A : Y.Modules} [MonObj A] {n : I → ℕ} {H : D → Y.Modules}
    {j : ∀ m, H m ⟶ A} {w : D → I → ℤ} {b : I → (𝟙_ Y.Modules ⟶ A)}
    {t : ∀ i, Fin (n i) → Γ(Y, ⊤)} {d : ∀ i, Fin (n i) → ℕ}

variable [Fintype I]

/-- Twists preserve the local index and geometric stability independently. -/
theorem IsStableOrdered.tensor_line {M : RayDiagram n A} (h : IsStableOrdered j w b t d M) :
    IsStableOrdered j w b t d ((tensorBy L.obj).obj M) := by
  refine ⟨h.toIsOrdered.tensor_line L, ?_, ?_⟩
  · rw [filtration_tensorBy]
    exact (hasLocalDiagonalIndex_tensor_line_iff L _ _ _).mpr h.index
  · rw [filtration_tensorBy]
    exact (geometricallyIndexStable_tensor_line_iff L M.W (fun i ↦ filtration M i 0)).mpr h.stable

/-- The autoequivalence on stable objects has the same action on every
label and arrow as its underlying ordered autoequivalence. -/
abbrev StableOrdered.tensorLineEquivalence :
    StableOrdered j w b t d ≌ StableOrdered j w b t d :=
  Modules.tensorLineEquivalence L (IsStableOrdered j w b t d)
    (fun _ h ↦ h.tensor_line L) (fun _ h ↦ h.tensor_line L.dual)

end AlgebraicGeometry.Scheme.Modules.Filtration
