/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Criterion
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Finite

/-! # Trace comparison for coevaluation coefficients -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {P E : C} {d : ℤ}

section

variable
    {k : Type*} [CommSemiring k] [Linear k C] {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    {X : C} {T : Triangle C} (e : T.obj₂ ≅ X)
    (hT : (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) T)
    (hX : Linear.hasTraceDuality τ X)
    (n : ℤ) [(shiftFunctor C (d - n)).Linear k]

include ho e hT hX in
/-- A coevaluation triangle gives finiteness on the covariant side
of the trace pairing. -/
theorem finite_hom_shift_of_coevaluation
    (h : Module.Finite k (E⟦n⟧ ⟶ E⟦n⟧)) [Module.Free k (P ⟶ X⟦d - n⟧)] :
    Module.Finite k (P ⟶ X⟦d - n⟧) :=
  (hX.finite_hom_shift_iff_of_bijective_precomp n (s := 𝟙 P)
    (by simp only [Category.id_comp]; exact Function.bijective_id)).mp
      (finite_hom_of_coevaluation ho e hT n h)

end

variable {J : Type*} [Category* J] {X : J ⥤ C}
    {k : Type*} [Field k] [Linear k C] {τ : (P ⟶ E⟦d⟧) →ₗ[k] k}
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    (hEnd : Function.Bijective (algebraMap k (End E)))
    {T : J ⥤ Triangle C} (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (hX : ∀ j, Linear.hasTraceDuality τ (X.obj j))
    (n : ℤ) [(shiftFunctor C n).Linear k] [(shiftFunctor C (d - n)).Linear k]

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

end CategoryTheory.ObjectProperty
