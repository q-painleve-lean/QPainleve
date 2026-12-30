/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Diagram
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Trace.Finite

/-! # Trace comparison for coevaluation coefficients -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {P E : C} {d : ℤ}

variable {J : Type*} [Category* J] {X : J ⥤ C}
    {k : Type*} [CommSemiring k] [Linear k C] {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Bijective (algebraMap k (End E)))
    {T : J ⥤ Triangle C} (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (hX : ∀ j, Linear.hasTraceDuality τ (X.obj j))
    (n : ℤ) [(shiftFunctor C n).Linear k] [(shiftFunctor C (d - n)).Linear k]
    [∀ j, Module.Free k (P ⟶ (X.obj j)⟦d - n⟧)]

/-- Express each coefficient in terms of morphisms from the trace source
in the complementary degree. -/
def diagramCoefficientTraceEquiv (j : J) :
    (P ⟶ (X.obj j)⟦d - n⟧) ≃ₗ[k] (E ⟶ (T.obj j).obj₃⟦-n⟧) :=
  have := finite_hom_shift_of_coevaluation ho (e.app j) (hT j) (hX j) n
    (End.finite_of_surjective_algebraMap ((shiftFunctor C n).surjective_algebraMap_end
      hEnd.surjective))
  ((hX j).homShiftEquivDual n).flip.trans (diagramCoefficientDualEquiv ho hEnd e hT n j).symm

/-- Characterization of the comparison by the trace. -/
@[simp high] theorem diagramCoefficientDualEquiv_apply_traceEquiv (j : J) (a : P ⟶ (X.obj j)⟦d - n⟧)
    (b : X.obj j ⟶ E⟦n⟧) :
    diagramCoefficientDualEquiv ho hEnd e hT n j
      (diagramCoefficientTraceEquiv ho hEnd e hT hX n j a) b =
      τ (a ≫ b⟦d - n⟧' ≫ (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) := by
  have := finite_hom_shift_of_coevaluation ho (e.app j) (hT j) (hX j) n
    (End.finite_of_surjective_algebraMap ((shiftFunctor C n).surjective_algebraMap_end
      hEnd.surjective))
  rw [diagramCoefficientTraceEquiv, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.flip_apply, (hX j).homShiftEquivDual_apply]

@[simp] theorem trace_apply_diagramCoefficientTraceEquiv_symm (j : J) (a : E ⟶ (T.obj j).obj₃⟦-n⟧)
    (b : X.obj j ⟶ E⟦n⟧) :
    τ ((diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm a ≫ b⟦d - n⟧' ≫
      (shiftFunctorAdd' C n (d - n) d (by lia)).inv.app E) =
      diagramCoefficientDualEquiv ho hEnd e hT n j a b := by
  rw [← diagramCoefficientDualEquiv_apply_traceEquiv ho hEnd e hT hX,
    LinearEquiv.apply_symm_apply]

theorem diagramCoefficientTraceEquiv_naturality {i j : J} (f : i ⟶ j)
    (a : P ⟶ (X.obj i)⟦d - n⟧) :
    diagramCoefficientTraceEquiv ho hEnd e hT hX n j (a ≫ (X.map f)⟦d - n⟧') =
      diagramCoefficientTraceEquiv ho hEnd e hT hX n i a ≫ (T.map f).hom₃⟦-n⟧' := by
  apply (diagramCoefficientDualEquiv ho hEnd e hT n j).injective
  ext b
  rw [diagramCoefficientDualEquiv_naturality, diagramCoefficientDualEquiv_apply_traceEquiv,
    diagramCoefficientDualEquiv_apply_traceEquiv]
  simp

/-- The comparison has an inverse natural in the diagram. -/
theorem diagramCoefficientTraceEquiv_symm_naturality {i j : J} (f : i ⟶ j)
    (a : E ⟶ (T.obj i).obj₃⟦-n⟧) :
    (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).symm (a ≫ (T.map f).hom₃⟦-n⟧') =
      (diagramCoefficientTraceEquiv ho hEnd e hT hX n i).symm a ≫ (X.map f)⟦d - n⟧' := by
  apply (diagramCoefficientTraceEquiv ho hEnd e hT hX n j).injective
  rw [LinearEquiv.apply_symm_apply, diagramCoefficientTraceEquiv_naturality,
    LinearEquiv.apply_symm_apply]

end CategoryTheory.ObjectProperty
