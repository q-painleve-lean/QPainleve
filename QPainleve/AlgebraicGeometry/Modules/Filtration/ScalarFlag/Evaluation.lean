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

/-- Intrinsic equations for a flag. Each factor is acted on by the
whole line through its own evaluation. No reference section is needed.
The evaluations need not be isomorphisms. -/
structure IsEvaluationFlag (a : Fin n → (L ⟶ 𝟙_ Y.Modules)) : Prop where
  first : P 0 = U
  last : P (Fin.last n) = V
  mono : Monotone P
  rank : ∀ i : Fin n, isVectorBundleOfRank Y (d i)
    (Limits.cokernel (Subobject.ofLE _ _ (mono i.castSucc_le_succ)))
  lowers : ∀ i : Fin n, (P i.castSucc).Factors (Action.evaluationDifference W j (P i.succ) (a i))

/-- With a frame for the line, the intrinsic equations are precisely the
scalar flag equations for the coordinates of the evaluations in that frame. -/
theorem isScalarFlag_iff_evaluationFlag (a : Fin n → (L ⟶ 𝟙_ Y.Modules))
    (t : Fin n → Γ(Y, ⊤)) (ht : ∀ i, e.inv ≫ a i = globalSectionsSmul _ (t i)) :
    IsScalarFlag (Action.operator W (e.inv ≫ j)) t d U V P ↔
      IsEvaluationFlag W j d U V P a := by
  have H (i : Fin n) :=
    Action.factors_evaluation_iff W j e (P i.succ) (P i.castSucc) (a i) (t i) (ht i)
  exact ⟨fun h ↦ { h with lowers := fun i ↦ (H i).mpr (h.scalar i) },
    fun h ↦ { h with scalar := fun i ↦ (H i).mp (h.lowers i) }⟩

/-- Coordinates relative to a marked evaluation give the ratios of evaluations. -/
theorem isScalarFlag_relativeUnit_iff_evaluationFlag :
    IsScalarFlag (Action.operator W (e.inv ≫ j)) (fun i ↦ ↑(relativeUnit e (b i))) d U V P ↔
      IsEvaluationFlag W j d U V P (fun i ↦ (b i).hom) := by
  exact isScalarFlag_iff_evaluationFlag W j e d U V P _ _ fun i ↦ by
    rw [← comp_globalSectionsSmul_relativeUnit e (b i), Iso.inv_hom_id_assoc]

/-- The set of scalar flags is independent of the reference evaluation.
The ordered list can be empty, and no pair of values needs to be distinct. -/
theorem isScalarFlag_relativeUnit_iff (e' : L ≅ 𝟙_ Y.Modules) :
    IsScalarFlag (Action.operator W (e.inv ≫ j)) (fun i ↦ ↑(relativeUnit e (b i))) d U V P ↔
    IsScalarFlag (Action.operator W (e'.inv ≫ j)) (fun i ↦ ↑(relativeUnit e' (b i))) d U V P := by
  rw [isScalarFlag_relativeUnit_iff_evaluationFlag, isScalarFlag_relativeUnit_iff_evaluationFlag]

end AlgebraicGeometry.Scheme.Modules.Filtration
