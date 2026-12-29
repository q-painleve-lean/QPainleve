/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Orthogonal
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Generators
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.ExtensionTriangle

/-! # Detecting coevaluation by vanishing from the trace source -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.ObjectProperty

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {k : Type*} [Field k] [Linear k C] {P E : C} {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k} {T : Triangle C}

/-- Duality on the generator and the input suffices to obtain duality on
the fibre, even if the last term is only known to be in the thick envelope. -/
theorem of_fibre (hE : hasTraceDuality τ E) (hX : hasTraceDuality τ T.obj₂)
    (hT : T ∈ distTriang _) (hY : (singleton E).triangEnvelope T.obj₃) :
    hasTraceDuality τ T.obj₁ := by
  have h : (singleton E).triangEnvelope ≤ hasTraceDuality τ :=
    (triangEnvelope_le_iff _).mpr (singleton_le_iff.mpr hE)
  exact (hasTraceDuality τ).ext_of_isTriangulatedClosed₁ T hT hX (h _ hY)

/-- Covariant test for a candidate coevaluation triangle. No duality
hypothesis on the unknown fibre is needed. -/
theorem coevaluation_iff_subsingleton_hom_shift (hE : hasTraceDuality τ E)
    (hX : hasTraceDuality τ T.obj₂) (hT : T ∈ distTriang _)
    (hY : (singleton E).triangEnvelopeIter 0 T.obj₃) :
    (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) T ↔
      ∀ n : ℤ, Subsingleton (P ⟶ T.obj₁⟦n⟧) := by
  have hB := hE.of_fibre hX hT ((triangEnvelopeIter_le_triangEnvelope _ 0) _ hY)
  rw [extensionTriangles_iff, and_iff_right hT, and_iff_left hY,
    leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
  simpa only [subsingleton_iff_forall_eq (0 : _ ⟶ _)] using
    hB.forall_subsingleton_hom_shift_iff

end CategoryTheory.Linear.hasTraceDuality
