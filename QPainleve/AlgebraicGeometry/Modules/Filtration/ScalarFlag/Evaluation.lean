/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.AlgebraicGeometry.LineBundle.RelativeUnit
public import QPainleve.AlgebraicGeometry.Modules.Filtration.Action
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

namespace Action

variable (U V : Subobject W.X)

/-- Difference between the action of the whole line on a step and the map
given by its evaluation. Vanishing modulo the previous step is the flag equation. -/
def evaluationDifference (b : L ⟶ 𝟙_ Y.Modules) : L ⊗ (U : Y.Modules) ⟶ W.X :=
  (j ⊗ₘ U.arrow) ≫ ModObj.smul (M := A) (X := W.X) - (b ⊗ₘ U.arrow) ≫ (λ_ W.X).hom

theorem evaluationDifference_def (b : L ⟶ 𝟙_ Y.Modules) :
    evaluationDifference W j U b =
      (j ⊗ₘ U.arrow) ≫ ModObj.smul (M := A) (X := W.X) -
        (b ⊗ₘ U.arrow) ≫ (λ_ W.X).hom := by rfl

/-- Evaluate the difference of the two maps from the line tensored with a
step. The scalar is arbitrary and can vanish. -/
theorem evaluation_difference (b : L ⟶ 𝟙_ Y.Modules) (r : Γ(Y, ⊤))
    (hr : e.inv ≫ b = globalSectionsSmul _ r) :
    ((λ_ (U : Y.Modules)).inv ≫ (e.inv ▷ (U : Y.Modules))) ≫
      evaluationDifference W j U b =
      U.arrow ≫ (operator W (e.inv ≫ j) - W.X.globalSectionsSmul r) := by
  rw [evaluationDifference_def, Preadditive.comp_sub, Preadditive.comp_sub,
    Category.assoc, Category.assoc,
    whiskerRight_comp_tensorHom_assoc, whiskerRight_comp_tensorHom_assoc, hr,
    tensorHom_def', tensorHom_def', Category.assoc, Category.assoc,
    ← leftUnitor_inv_naturality_assoc, ← leftUnitor_inv_naturality_assoc, operator_def,
    globalSectionsSmul_whiskerRight, globalSectionsSmul_naturality,
    Iso.inv_hom_id_assoc]

/-- The intrinsic lowering condition agrees with the scalar relation for
one normalized section. The maps of steps need not remain monic on pullback. -/
theorem factors_evaluation_iff (b : L ⟶ 𝟙_ Y.Modules) (r : Γ(Y, ⊤))
    (hr : e.inv ≫ b = globalSectionsSmul _ r) :
    V.Factors (evaluationDifference W j U b) ↔
    V.Factors (U.arrow ≫ (operator W (e.inv ≫ j) - W.X.globalSectionsSmul r)) := by
  rw [← evaluation_difference W j e U b r hr, Subobject.factors_comp_iff_of_isSplitEpi]

/-- Compare a labeled evaluation with any reference evaluation. -/
theorem factors_relativeUnit_iff (b : L ≅ 𝟙_ Y.Modules) :
    V.Factors (U.arrow ≫
      (operator W (e.inv ≫ j) - W.X.globalSectionsSmul ↑(relativeUnit e b))) ↔
    V.Factors (evaluationDifference W j U b.hom) :=
  (factors_evaluation_iff W j e U V b.hom _ (by
    rw [← comp_globalSectionsSmul_relativeUnit e b, Iso.inv_hom_id_assoc])).symm

end Action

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
