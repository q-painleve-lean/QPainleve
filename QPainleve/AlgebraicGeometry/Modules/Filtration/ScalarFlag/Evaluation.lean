/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action.Basic
public import QPainleve.AlgebraicGeometry.Modules.Filtration.ScalarFlag.Basic

/-! # Flag equations for the action of a line of algebra elements

On a step, compare the action and the evaluation on the whole line.
A trivialization of the line turns this into a scalar equation on the
module. Changing the trivialization changes the operator and its scalar
together and leaves the admissible flags unchanged.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules.Filtration

variable {Y : Scheme.{u}} {A L : Y.Modules} [MonObj A] (W : Mod Y.Modules A)
    (j : L ⟶ A) (e : L ≅ 𝟙_ Y.Modules)

variable {n : ℕ} (b : Fin n → (L ≅ 𝟙_ Y.Modules))
    (d : Fin n → ℕ) (U V : Subobject W.X) (P : Fin (n + 1) → Subobject W.X)

/-- The set of scalar flags is independent of the reference evaluation.
The ordered list can be empty, and no pair of values needs to be distinct. -/
theorem isScalarFlag_relativeUnit_iff (e' : L ≅ 𝟙_ Y.Modules) :
    IsScalarFlag (Action.operator W (e.inv ≫ j)) (fun i ↦ ↑(relativeUnit e (b i))) d U V P ↔
    IsScalarFlag (Action.operator W (e'.inv ≫ j)) (fun i ↦ ↑(relativeUnit e' (b i))) d U V P := by
  have H (i : Fin n) :=
    (Action.factors_relativeUnit_iff W j e (P i.succ) (P i.castSucc) (b i)).trans
      (Action.factors_relativeUnit_iff W j e' (P i.succ) (P i.castSucc) (b i)).symm
  exact ⟨fun h ↦ { h with scalar := fun i ↦ (H i).mp (h.scalar i) },
    fun h ↦ { h with scalar := fun i ↦ (H i).mpr (h.scalar i) }⟩

end AlgebraicGeometry.Scheme.Modules.Filtration
