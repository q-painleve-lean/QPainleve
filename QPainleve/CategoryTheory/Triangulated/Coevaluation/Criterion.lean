/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Finite
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Diagram

/-! # Finiteness criterion for simultaneous coevaluation -/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]
    {E : C}
    {k : Type*} [CommSemiring k] [Linear k C]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))

variable {J : Type*} [Category* J] {X : J ⥤ C}

include ho in
/-- For projective graded maps into the shifts of the generator, objectwise
finiteness characterizes simultaneous coevaluation. No uniform bound is required. -/
theorem exists_coevaluation_triangle_diagram_iff [IsIdempotentComplete C]
    [∀ i : ℤ, (shiftFunctor C i).Linear k]
    [∀ j (n : ℤ), Module.Projective k (X.obj j ⟶ E⟦n⟧)]
    (h : Function.Surjective (algebraMap k (End E))) :
    (∃ T : J ⥤ Triangle C, Nonempty (T ⋙ Triangle.π₂ ≅ X) ∧
      ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
        ((singleton E).triangEnvelopeIter 0) (T.obj j)) ↔
      ∀ j, Set.Finite {n : ℤ | Nontrivial (X.obj j ⟶ E⟦n⟧)} ∧
        ∀ n : ℤ, Module.Finite k (X.obj j ⟶ E⟦n⟧) := by
  constructor
  · rintro ⟨T, ⟨e⟩, hT⟩ j
    exact ⟨finite_support_of_coevaluation ho (e.app j) (hT j),
      fun n ↦ finite_hom_of_coevaluation ho (e.app j) (hT j) n
        (End.finite_of_surjective_algebraMap ((shiftFunctor C n).surjective_algebraMap_end h))⟩
  · intro hx
    exact exists_coevaluation_triangle_diagram ho h (fun j ↦ (hx j).1) (fun j ↦ (hx j).2)
      (fun _ _ ↦ inferInstance)

end CategoryTheory.ObjectProperty
