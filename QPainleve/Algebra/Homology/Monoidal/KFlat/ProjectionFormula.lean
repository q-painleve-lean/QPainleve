/-
Copyright (c) 2026 The QPainleve contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The QPainleve contributors
-/
module

public import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.Tensor.ProjectionFormula
import TauCeti.Algebra.Homology.Monoidal.Tensor.Symmetry

/-! # K-flatness for the outer functor in a projection formula -/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory HomologicalComplex

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalPreadditive C] [MonoidalPreadditive D]
    [BraidedCategory C] [BraidedCategory D]
    [∀ K E : CochainComplex C ℤ, HasTensor K E]
    [∀ K E : CochainComplex D ℤ, HasTensor K E]

/-- If both functors in the projection formula are exact, the functor on the
outside preserves K-flatness. An acyclic test complex can be transported
through the other functor before tensoring. Neither functor needs to be faithful. -/
theorem isKFlat_mapHomologicalComplex_obj_of_projectionFormula_of_exact
    (L : D ⥤ C) (G : C ⥤ D) [L.Additive] [G.PreservesZeroMorphisms]
    [L.PreservesHomology] [G.PreservesHomology]
    (e : G.prod (𝟭 D) ⋙ tensor D ⋙ L ≅ (𝟭 C).prod L ⋙ tensor C)
    (K : CochainComplex D ℤ) [K.IsKFlat]
    [∀ (A : CochainComplex C ℤ) (n : ℤ), PreservesColimit (Discrete.functor
      (fun pq : { pq : ℤ × ℤ // pq.1 + pq.2 = n } ↦
        G.obj (A.X pq.val.1) ⊗ K.X pq.val.2)) L] :
    CochainComplex.IsKFlat ((L.mapHomologicalComplex (.up ℤ)).obj K) := by
  rw [CochainComplex.isKFlat_iff]
  intro A hA
  have hGA : ((G.mapHomologicalComplex (.up ℤ)).obj A).Acyclic := fun n ↦
    (G.mapHomologicalComplex_obj_exactAt_iff A n).2 ((hA n).map G)
  have h := CochainComplex.IsKFlat.acyclic_tensor (K := K) _ hGA
  intro n
  refine ExactAt.of_iso ?_ (L.projectionFormulaHomologicalComplexIso G e A K ≪≫
    tensorBraiding _ _)
  rw [L.mapHomologicalComplex_obj_exactAt_iff]
  exact (ExactAt.of_iso (h n) (tensorBraiding _ _)).map L

end CategoryTheory.Functor
