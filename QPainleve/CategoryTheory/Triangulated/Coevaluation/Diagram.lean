/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Existence
public import QPainleve.CategoryTheory.Triangulated.Orthogonal.Extension.Triangle
public import QPainleve.CategoryTheory.Triangulated.Coevaluation.Dual

/-!
# Functorial coevaluation

Objectwise finite projectivity suffices to realize a whole diagram by
coevaluation triangles. For each d the dual coefficients then vary
covariantly with the input diagram.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace CategoryTheory

variable {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [HasZeroObject C] [Pretriangulated C]

namespace ObjectProperty

variable {J : Type*} [Category* J] {X : J ⥤ C} {E : C}
    {R : Type*} [CommSemiring R] [Linear R C]
    (ho : ∀ n : ℤ, n ≠ 0 → Subsingleton (E ⟶ E⟦n⟧))

include ho in
/-- Simultaneous coevaluation, with no common bound on the degrees or
number of generators across the diagram. -/
theorem exists_coevaluation_triangle_diagram [IsIdempotentComplete C]
    [∀ n : ℤ, (shiftFunctor C n).Linear R]
    (hEnd : Function.Surjective (algebraMap R (End E)))
    (hs : ∀ j, Set.Finite {n : ℤ | Nontrivial (X.obj j ⟶ E⟦n⟧)})
    (hf : ∀ j (n : ℤ), Module.Finite R (X.obj j ⟶ E⟦n⟧))
    (hp : ∀ j (n : ℤ), Module.Projective R (X.obj j ⟶ E⟦n⟧)) :
    ∃ T : J ⥤ Triangle C, Nonempty (T ⋙ Triangle.π₂ ≅ X) ∧
      ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
        ((singleton E).triangEnvelopeIter 0) (T.obj j) := by
  have h := ((singleton E).triangEnvelopeIter_le_triangEnvelope 0).trans
    (le_rightOrthogonal_leftOrthogonal _)
  have hx (j : J) :=
    extensionProduct_leftOrthogonal_triangEnvelopeIter_zero_of_finite_projective_hom_shift
      ho hEnd (hs j) (hf j) (hp j)
  exact ⟨extensionTriangleDiagram h hx, ⟨extensionTriangleDiagramIso h hx⟩,
    extensionTriangleDiagram_mem h hx⟩

variable (hEnd : Function.Bijective (algebraMap R (End E)))
    {T : J ⥤ Triangle C} (e : T ⋙ Triangle.π₂ ≅ X)
    (hT : ∀ j, (singleton E).triangEnvelope.leftOrthogonal.extensionTriangles
      ((singleton E).triangEnvelopeIter 0) (T.obj j))
    (d : ℤ) [(shiftFunctor C d).Linear R]

/-- Dual coefficient of the original diagram at j. Take d = 2 to read off
the coefficient with the surface shift. -/
def diagramCoefficientDualEquiv (j : J) :
    (E ⟶ (T.obj j).obj₃⟦-d⟧) ≃ₗ[R] Module.Dual R (X.obj j ⟶ E⟦d⟧) :=
  have hj := (extensionTriangles_iff _ _ _).mp (hT j)
  (coefficientDualEquiv ho hEnd hj.1 hj.2.1 hj.2.2 d).trans
    (Linear.homCongr R (e.app j).symm (Iso.refl _)).dualMap

@[simp] theorem diagramCoefficientDualEquiv_apply (j : J)
    (a : E ⟶ (T.obj j).obj₃⟦-d⟧) (b : X.obj j ⟶ E⟦d⟧) :
    diagramCoefficientDualEquiv ho hEnd e hT d j a b =
      let hj := (extensionTriangles_iff _ _ _).mp (hT j)
      coefficientDualEquiv ho hEnd hj.1 hj.2.1 hj.2.2 d a (e.hom.app j ≫ b) := by
  simp [diagramCoefficientDualEquiv, Linear.homCongr_apply]

/-- A map of indices acts on coefficients by the dual of precomposition. -/
theorem diagramCoefficientDualEquiv_naturality {i j : J} (f : i ⟶ j)
    (a : E ⟶ (T.obj i).obj₃⟦-d⟧) (b : X.obj j ⟶ E⟦d⟧) :
    diagramCoefficientDualEquiv ho hEnd e hT d j (a ≫ (T.map f).hom₃⟦-d⟧') b =
      diagramCoefficientDualEquiv ho hEnd e hT d i a (X.map f ≫ b) := by
  simp only [diagramCoefficientDualEquiv_apply]
  have hi := (extensionTriangles_iff _ _ _).mp (hT i)
  have hj := (extensionTriangles_iff _ _ _).mp (hT j)
  rw [coefficientDualEquiv_naturality ho hEnd hi.1 hi.2.1 hi.2.2 d
    hj.1 hj.2.1 hj.2.2 (T.map f), ← Category.assoc]
  exact congrArg _ (by simpa using e.hom.naturality_assoc f b)

end ObjectProperty

end CategoryTheory
