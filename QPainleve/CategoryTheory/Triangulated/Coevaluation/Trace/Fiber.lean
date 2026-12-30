/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Orthogonal
import TauCeti.CategoryTheory.ObjectProperty.Orthogonal
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Thick
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Extension.Triangle

/-! # Detecting coevaluation by vanishing from the trace source -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

open CategoryTheory.ObjectProperty

namespace CategoryTheory.Linear.hasTraceDuality

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {k : Type*} [CommRing k] [Linear k C] {P E : C} [∀ X : C, IsSemisimpleModule k (P ⟶ X)]
    {d : ℤ}
    {τ : (P ⟶ E⟦d⟧) →ₗ[k] k} {T : Triangle C}

/-- The trace source detects left orthogonality of the fiber whenever the
last term belongs to the thick envelope of the trace target. -/
theorem leftOrthogonal_obj₁_iff_subsingleton_hom_shift
    [∀ n : ℤ, Module.Projective k (P ⟶ T.obj₁⟦n⟧)] (hE : hasTraceDuality τ E)
    (hX : hasTraceDuality τ T.obj₂) (hT : T ∈ distTriang _)
    (hY : (singleton E).triangEnvelope T.obj₃) :
    (singleton E).triangEnvelope.leftOrthogonal T.obj₁ ↔
      ∀ n : ℤ, Subsingleton (P ⟶ T.obj₁⟦n⟧) := by
  rw [leftOrthogonal_triangEnvelope, leftOrthogonal_shiftClosure_singleton_iff]
  simpa only [subsingleton_iff_forall_eq (0 : _ ⟶ _)] using
    (hE.fiber hX hT hY).forall_subsingleton_hom_shift_iff

/-- Covariant test for a candidate coevaluation triangle. No duality
hypothesis on the unknown fiber is needed. -/
theorem coevaluation_iff_subsingleton_hom_shift
    [∀ n : ℤ, Module.Projective k (P ⟶ T.obj₁⟦n⟧)] (hE : hasTraceDuality τ E)
    (hX : hasTraceDuality τ T.obj₂) (hT : T ∈ distTriang _)
    (hY : (singleton E).triangEnvelopeIter 0 T.obj₃) :
    (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) T ↔
      ∀ n : ℤ, Subsingleton (P ⟶ T.obj₁⟦n⟧) := by
  rw [extensionTriangles_iff, and_iff_right hT, and_iff_left hY]
  exact hE.leftOrthogonal_obj₁_iff_subsingleton_hom_shift hX hT
    ((triangEnvelopeIter_le_triangEnvelope _ 0) _ hY)

end CategoryTheory.Linear.hasTraceDuality
