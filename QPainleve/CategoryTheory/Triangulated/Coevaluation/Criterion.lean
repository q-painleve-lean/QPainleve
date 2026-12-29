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
    {J : Type*} [Category* J] {X : J ⥤ C} {E : C}
    {k : Type*} [CommSemiring k] [Linear k C]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))
    {T : J ⥤ Triangle C} (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (n : ℤ) [(shiftFunctor C n).Linear k]

include ho e hT in
/-- Only finitely many shifts receive maps from any given vertex. -/
theorem finite_support_of_coevaluation (j : J) :
    Set.Finite {n : ℤ | Nontrivial (X.obj j ⟶ E⟦n⟧)} := by
  have hj := (extensionTriangles_iff _ _ _).mp (hT j)
  refine (finite_support_hom_shift_of_triangEnvelopeIter_zero_singleton ho hj.2.2).subset
    fun n hn ↦ ?_
  let a := Equiv.ofBijective _
    ((leftOrthogonal_obj₁_iff_bijective_precomp hj.1 E).mp hj.2.1 n)
  exact (a.trans (e.app j).homFromEquiv).nontrivial_congr.mpr hn

include ho e hT in
/-- Coevaluation with values in the additive closure forces finiteness
of every graded component. -/
theorem finite_hom_of_coevaluation (h : Function.Surjective (algebraMap k (End E)))
    (j : J) : Module.Finite k (X.obj j ⟶ E⟦n⟧) := by
  have hj := (extensionTriangles_iff _ _ _).mp (hT j)
  have hy := finite_hom_of_triangEnvelopeIter_zero_singleton ho h
    (((singleton E).triangEnvelopeIter 0).le_shift (-n) _ hj.2.2)
  let a := coefficientHomEquiv k hj.1 hj.2.1 ((singleton E).le_triangEnvelope E (by simp)) n
  let b := Linear.homCongr k (e.app j) (Iso.refl (E⟦n⟧))
  exact (Module.Finite.equiv_iff (a.trans b)).mp hy

variable {F : Type*} [Field F] [Linear F C]

include ho in
/-- Over a field the two objectwise finiteness conditions characterize existence
of simultaneous coevaluation, with no uniform bound on the diagram. -/
theorem exists_coevaluation_triangle_diagram_iff [IsIdempotentComplete C]
    [∀ i : ℤ, (shiftFunctor C i).Linear F]
    (h : Function.Surjective (algebraMap F (End E))) :
    (∃ T : J ⥤ Triangle C, Nonempty (T ⋙ Triangle.π₂ ≅ X) ∧
      ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
        ((singleton E).triangEnvelopeIter 0) (T.obj j)) ↔
      ∀ j, Set.Finite {n : ℤ | Nontrivial (X.obj j ⟶ E⟦n⟧)} ∧
        ∀ n : ℤ, Module.Finite F (X.obj j ⟶ E⟦n⟧) := by
  constructor
  · rintro ⟨T, ⟨e⟩, hT⟩ j
    exact ⟨finite_support_of_coevaluation ho e hT j,
      fun n ↦ finite_hom_of_coevaluation ho e hT n h j⟩
  · intro hx
    exact exists_coevaluation_triangle_diagram ho h (fun j ↦ (hx j).1) (fun j ↦ (hx j).2)
      (fun _ _ ↦ inferInstance)

end CategoryTheory.ObjectProperty
