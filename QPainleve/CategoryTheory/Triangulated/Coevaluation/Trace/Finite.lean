/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Finite
public import QPainleve.CategoryTheory.Triangulated.TraceDuality.Finite

/-! # Finiteness on the covariant side of a coevaluation triangle -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {P E : C} {d : ℤ}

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

end CategoryTheory.ObjectProperty
